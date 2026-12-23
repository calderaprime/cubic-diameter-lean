module

public meta import Lean.Elab.Command
public meta import Lean.Meta.AppBuilder

/-!
# Refutations of propositional formulas as small proof terms

`Inp : (ι → Prop) → Prop` says that a valuation `V` of the variables `ι` satisfies a list of clause families. To show
`∀ V, ¬ Inp V` we fix one valuation `model Inp` (which satisfies `Inp` if any does) and write
* `F Inp` for "`model Inp` does not satisfy `Inp`" (the goal),
* `a Inp i` for "variable `i` is false, or the goal holds", `b Inp i` for "variable `i` is true, or the goal holds".
A clause becomes a function from "all its literals are false" to `F Inp`; all statements are closed terms.
The commands below turn a refutation found by a SAT solver (LRAT, prepared by `tools/sat2lean.py`) into one theorem per
derived clause. Nothing here is trusted: every theorem is a proof term, checked by the kernel like any other.

* `sat_problem P : Inp` makes the goal `P.F` and the resolution rules `P.d.k.j` for clauses of at most 8 literals.
* `sat_family P.fam := t` translates `t : ∀ V, Inp V → ∀ (parameters), (conditions) → clause` to the closed form.
* `sat_part P [fam₁, …] "…"` adds a part of the refutation. For variable number `i` it makes the short names
  `P.a.i := a Inp v`, `P.b.i := b Inp v` and `P.n.i : (P.a.i → P.F) → P.b.i`, `P.p.i : (P.b.i → P.F) → P.a.i`
  (short names keep the types small, which makes the kernel about four times faster), and one theorem `P.c.j` per clause.
* `sat_end P thm` proves `thm : ∀ V, ¬ Inp V` from the last constant.
-/

@[expose] public section

namespace SatKernel

variable {ι : Type} {Inp : (ι → Prop) → Prop}

instance : Nonempty (ι → Prop) := ⟨fun _ => True⟩

/-- One valuation, satisfying `Inp` if any does. -/
noncomputable def model (Inp : (ι → Prop) → Prop) : ι → Prop := Classical.epsilon Inp

theorem model_spec {V : ι → Prop} (h : Inp V) : Inp (model Inp) := Classical.epsilon_spec ⟨V, h⟩

/-- The goal. -/
def F (Inp : (ι → Prop) → Prop) : Prop := Inp (model Inp) → False
/-- Variable `i` is false (or the goal holds). -/
def a (Inp : (ι → Prop) → Prop) (i : ι) : Prop := model Inp i → F Inp
/-- Variable `i` is true (or the goal holds). -/
def b (Inp : (ι → Prop) → Prop) (i : ι) : Prop := a Inp i → F Inp

theorem mkB (Inp : (ι → Prop) → Prop) (i : ι) (h : a Inp i → F Inp) : b Inp i := h
theorem mkA (Inp : (ι → Prop) → Prop) (i : ι) (h : b Inp i → F Inp) : a Inp i := fun v => h (fun g => g v)
theorem toT (hI : Inp (model Inp)) {i : ι} (h : b Inp i) : model Inp i :=
  Classical.byContradiction fun n => h (fun v => absurd v n) hI
theorem toN (hI : Inp (model Inp)) {i : ι} (h : a Inp i) : ¬ model Inp i := fun v => h v hI

/-- `Refutes V l`: not all literals of `l` are false; `(true, i)` is the literal `i`, `(false, i)` its negation. -/
def Refutes (V : ι → Prop) (l : List (Bool × ι)) : Prop :=
  l.rec False (fun p _ r => p.1.rec (V p.2 → r) (¬ V p.2 → r))

/-- The closed form of `Refutes`. -/
def Clause (Inp : (ι → Prop) → Prop) (l : List (Bool × ι)) : Prop :=
  l.rec (F Inp) (fun p _ r => p.1.rec (b Inp p.2 → r) (a Inp p.2 → r))

theorem clause_of : ∀ l : List (Bool × ι), (Inp (model Inp) → Refutes (model Inp) l) → Clause Inp l
  | [], h => fun hI => h hI
  | (true, _) :: l, h => fun x => clause_of l fun hI => h hI (toN hI x)
  | (false, _) :: l, h => fun x => clause_of l fun hI => h hI (toT hI x)

theorem finish (h : F Inp) (V : ι → Prop) : ¬ Inp V := fun hV => h (model_spec hV)

end SatKernel

end

public meta section

namespace SatKernel
open Lean Meta Elab Command

private def ar (a b : Expr) : Expr := .forallE `x a b .default
private def lm (a b : Expr) : Expr := .lam `x a b .default

/-- the closed terms of a problem -/
structure Prob where
  pre : Name
  iota : Expr
  inp : Expr
  F : Expr

def Prob.of (pre : Name) (iota inp : Expr) : Prob := {pre, iota, inp, F := .const (.str pre "F") []}

/-- `SatKernel.n` applied to the problem -/
def Prob.gen (P : Prob) (n : Name) : Expr := mkApp2 (.const n []) P.iota P.inp

/-- the names `P.a.i`, `P.b.i`, `P.n.i`, `P.p.i` of variable `i` -/
structure VarC where
  a : Expr
  b : Expr
  n : Expr
  p : Expr
  deriving Inhabited

def VarC.of (pre : Name) (i : Nat) : VarC :=
  let c (s : String) : Expr := .const (.num (.str pre s) i) []
  ⟨c "a", c "b", c "n", c "p"⟩

def dirName (pre : Name) (k j : Nat) : Name := .num (.num (.str pre "d") k) j
def cName (pre : Name) (i : Nat) : Name := .num (.str pre "c") i

/-- largest clause length with ready-made resolution rules -/
def kmax : Nat := 8

/-- For a clause with `k` literals and pivot `A` at position `j`:
`∀ X₁ … X_{k-1} A B, ((A → F) → B) → (X₁ → … → A → … → F) → X₁ → … → X_{k-1} → B` -/
def dirDecl (P : Prob) (k j : Nat) : Declaration :=
  let prp : Expr := .sort .zero
  -- levels: X_i : i, A : k-1, B : k, the rule for the pivot : k+1, the clause : k+2, x_i : k+3+i, the pivot assumption : 2k+2
  let bv (d l : Nat) : Expr := .bvar (d-1-l)
  let nty := ar (ar (bv (k+1) (k-1)) P.F) (bv (k+2) k)
  let hty := (List.range k).foldr (fun i e =>
    let d := k + 2 + i
    ar (if i < j then bv d i else if i == j then bv d (k-1) else bv d (i-1)) e) P.F
  let bodyTy := (List.range (k-1)).foldr (fun i e => ar (bv (k+3+i) i) e) (bv (2*k+2) k)
  let d := 2*k+3
  let app := (List.range k).foldl (fun e i =>
    .app e (if i < j then bv d (k+3+i) else if i == j then bv d (2*k+2) else bv d (k+2+i))) (bv d (k+2))
  let val := .app (bv (2*k+2) (k+1)) (lm (bv (2*k+2) (k-1)) app)
  let val := (List.range (k-1)).foldr (fun i e => lm (bv (k+3+i) i) e) val
  let ty := (List.range (k+1)).foldr (fun _ e => ar prp e) (ar nty (ar hty bodyTy))
  let val := (List.range (k+1)).foldr (fun _ e => lm prp e) (lm nty (lm hty val))
  .thmDecl {name := dirName P.pre k j, levelParams := [], type := ty, value := val}

private def addThm (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name, levelParams := [], type, value})
/-- a proposition with a short name; the body stays visible to later modules -/
private def addProp (name : Name) (value : Expr) : CoreM Unit :=
  addDecl (forceExpose := true) (.defnDecl {name, levelParams := [], type := .sort .zero, value, hints := .abbrev, safety := .safe})

/-- `sat_problem P : Inp` -/
elab "sat_problem " x:ident " : " t:term : command => do
  let pre := (← getCurrNamespace) ++ x.getId
  liftTermElabM do
    let inp ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let inp ← instantiateMVars inp
    let .forallE _ (.forallE _ iota _ _) _ _ ← whnf (← inferType inp) | throwError "expected a predicate on valuations"
    unless inp.isConst && iota.isConst do throwError "the predicate and the type of variables must be constants"
    -- remember the predicate as the type of `P.inp`
    addDecl (.thmDecl {name := .str pre "inp", levelParams := [], type := ← mkEq inp inp, value := ← mkEqRefl inp})
    let P := Prob.of pre iota inp
    addProp (.str pre "F") (P.gen ``SatKernel.F)
    for k in [1:kmax+1] do for j in [0:k] do addDecl (dirDecl P k j)

def getProb (pre : Name) : CoreM Prob := do
  let some ci := (← getEnv).find? (.str pre "inp") | throwError "unknown problem {pre}"
  let .app (.app (.app _ ty) inp) _ := ci.type | throwError "bad problem {pre}"
  let .forallE _ (.forallE _ iota _ _) _ _ := ty | throwError "bad problem {pre}"
  return Prob.of pre iota inp

/-- the problem name, relative to the current namespace -/
def resolveProb (n : Name) : CommandElabM Name := do
  let ns ← getCurrNamespace
  return if (← getEnv).contains (.str (ns ++ n) "inp") then ns ++ n else n

/-- Translate `e : ty`, a clause family for the valuation `model Inp` (given `hI`), to the closed form. -/
partial def famGo (P : Prob) (hI ty e : Expr) (xs : Array Expr) (clean : Bool) : MetaM (Expr × Expr) := do
  let isLit (t : Expr) : Bool := t.isApp && t.appFn!.isAppOfArity ``SatKernel.model 2
  let ty := ty.headBeta
  match ty with
  | .forallE nm d bd bi =>
    let d := d.headBeta
    let lit (A i : Expr) (conv : Name) : MetaM (Expr × Expr) :=
      withLocalDeclD nm (.app A i) fun h => do
        let h' := mkAppN (.const conv []) #[P.iota, P.inp, hI, i, h]
        famGo P hI (bd.instantiate1 h') (.app e h') (xs.push h) true
    if isLit d then lit (P.gen ``SatKernel.b) d.appArg! ``SatKernel.toT
    else if d.isAppOfArity ``Not 1 && isLit d.appArg!.headBeta then lit (P.gen ``SatKernel.a) d.appArg!.headBeta.appArg! ``SatKernel.toN
    else
      if clean then throwError "parameters and conditions must come before the literals"
      withLocalDecl nm bi d fun h => famGo P hI (bd.instantiate1 h) (.app e h) (xs.push h) false
  | _ =>
    if ty.isConstOf ``False then
      return (← mkForallFVars xs (P.gen ``SatKernel.F), ← mkLambdaFVars xs (← mkLambdaFVars #[hI] e))
    else if ty.isAppOfArity ``Refutes 3 && !clean then
      let l := ty.appArg!
      return (← mkForallFVars xs (mkApp3 (.const ``Clause []) P.iota P.inp l),
        ← mkLambdaFVars xs (mkAppN (.const ``clause_of []) #[P.iota, P.inp, l, ← mkLambdaFVars #[hI] e]))
    else throwError "not a clause family: {ty}"

/-- `sat_family P name := t` with `t : ∀ V, Inp V → …` (`V` may be implicit) -/
elab "sat_family " x:ident n:ident " := " t:term : command => do
  let pre ← resolveProb x.getId
  liftTermElabM do
    let P ← getProb pre
    let model := mkApp2 (.const ``SatKernel.model []) P.iota P.inp
    let good := Expr.app P.inp model
    withLocalDeclD `hI good fun hI => do
      let mut e ← Term.elabTerm t none
      if let .forallE _ (.forallE ..) _ _ ← whnfCore (← inferType e) then e := .app e model
      let .forallE _ d _ _ ← whnfCore (← inferType e) | throwError "expected `∀ V, Inp V → …`"
      unless ← isDefEq d good do throwError "expected `∀ V, Inp V → …`"
      e ← instantiateMVars (.app e hI)
      if e.hasExprMVar then throwError "unassigned metavariables in {e}"
      let ty ← Core.transform (← instantiateMVars (← inferType e)) (pre := fun
        | .mdata _ e => return .visit e
        | _ => return .continue)
      let (ty, val) ← famGo P hI ty e #[] false
      addDecl (.thmDecl {name := (.str pre "fam") ++ n.getId, levelParams := [], type := ty, value := val})

/-! ### Reading the stream
Text over the 91 characters `#` to `~` without the backslash; a number is a list of digits: a digit below 60 ends it. -/

@[inline] def digit (s : ByteArray) (i : Nat) : Nat :=
  if i < s.size then
    let x := (s.get! i).toNat
    if x < 92 then x - 35 else x - 36
  else 0

/-- stands for anything a damaged stream refers to wrongly; the kernel rejects it -/
def bad : Expr := .const `SatKernel.badReference []

partial def rd (s : ByteArray) (i : Nat) : Nat × Nat :=
  let x := digit s i
  if x < 60 then (x, i+1) else
    let (y, i) := rd s (i+1)
    (x + 31 * y, i)

partial def rdN (s : ByteArray) (i n : Nat) (r : Array Nat) : Array Nat × Nat :=
  if n == 0 || i ≥ s.size then (r, i) else let (x, i) := rd s i; rdN s i (n-1) (r.push x)
def rdA (s : ByteArray) (i : Nat) : Array Nat × Nat := let (n, i) := rd s i; rdN s i n #[]

partial def args (s : ByteArray) (facts : Array Expr) (i n : Nat) (e : Expr) : Expr × Nat :=
  if n == 0 || i ≥ s.size then (e, i) else
    let (r, i) := rd s i
    args s facts i (n-1) (.app e (facts.getD r bad))
partial def nodes (s : ByteArray) (forms : Array (Expr × Nat)) (i n : Nat) (facts : Array Expr) : Array Expr × Nat :=
  if n == 0 || i ≥ s.size then (facts, i) else
    let (f, i) := rd s i
    let (h, k) := forms.getD f (bad, 0)
    let (e, i) := args s facts i k h
    nodes s forms i (n-1) (facts.push e)

partial def doms : Expr → Array Expr → Array Expr
  | .forallE _ t b _, r => doms b (r.push t)
  | _, r => r

/-- A constant of clause type `ty`, used with the literal at position `j-1` as pivot (`j = 0`: none), and the number of its arguments. -/
def head (P : Prob) (c ty : Expr) (j : Nat) : Expr × Nat :=
  let D := doms ty #[]
  if j == 0 then (c, D.size) else
    match D.getD (j-1) bad with
    | A@(.const (.num (.str _ s) i) _) =>
      let v := VarC.of P.pre i
      let h : Expr := .const (dirName P.pre D.size (j-1)) []
      (mkApp4 ((D.eraseIdx! (j-1)).foldl .app h) A (if s == "a" then v.b else v.a) (if s == "a" then v.n else v.p) c, D.size - 1)
    | _ => (bad, 0)

/-- The table of variables of a part: `i 0` for a variable that has its names already, `i 1 constructor arguments` for a new one. -/
partial def rdVars (P : Prob) (ctors : Array (Expr × Nat)) (s : ByteArray) (i n : Nat) (r : Array VarC) :
    CoreM (Array VarC × Nat) := do
  if n == 0 || i ≥ s.size then return (r, i)
  let (g, i) := rd s i
  let (new, i) := rd s i
  let v := VarC.of P.pre g
  let mut i := i
  if new == 1 then
    let (c, i') := rd s i
    let (h, k) := ctors.getD c (bad, 0)
    let (xs, i') := rdN s i' k #[]
    i := i'
    let x := xs.foldl (fun e x => .app e (.lit (.natVal x))) h
    addProp v.a.constName! (.app (P.gen ``SatKernel.a) x)
    addProp v.b.constName! (.app (P.gen ``SatKernel.b) x)
    addThm v.n.constName! (ar (ar v.a P.F) v.b) (.app (P.gen ``SatKernel.mkB) x)
    addThm v.p.constName! (ar (ar v.b P.F) v.a) (.app (P.gen ``SatKernel.mkA) x)
  rdVars P ctors s i (n-1) (r.push v)

/-- A clause family: constant, number of parameters, number of conditions `… = true`. -/
def famOf (pre n : Name) : MetaM (Expr × Nat × Nat) := do
  let nm := (.str pre "fam") ++ n
  let some ci := (← getEnv).find? nm | throwError "unknown clause family {nm}"
  let rec go (ty : Expr) (p c : Nat) : Nat × Nat :=
    match ty with
    | .forallE _ d b _ =>
      if d.isConstOf ``Nat && c == 0 then go b (p+1) c
      else if d.isAppOfArity ``Eq 3 then go b p (c+1)
      else (p, c)
    | _ => (p, c)
  let (p, c) := go ci.type 0 0
  return (.const nm [], p, c)

structure St where
  vars : Array VarC
  forms : Array (Expr × Nat) := #[]
  hints : Nat := 0
  lemmas : Nat := 0
  inputs : Nat := 0
  /-- nanoseconds for building terms, checking derived clauses, checking input clauses -/
  tBuild : Nat := 0
  tLemma : Nat := 0
  tInput : Nat := 0

private def litTy (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars.getD (l/2) ⟨bad, bad, bad, bad⟩; if l%2 == 0 then v.a else v.b

private def rfls (e : Expr) : Nat → Expr
  | 0 => e
  | n+1 => rfls (.app e (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))) n

/-- steps, until the end of the stream:
* `0 c j`: next entry of the table of forms: constant `c` with pivot position `j` (`0`: none),
* `1 c lits p n nodes`: constant `c`, a derived clause (`p = 0`) or a clause solved for the literal `p-1`,
* `2 c lits f params`: constant `c`, an instance of clause family `f`. -/
partial def steps (P : Prob) (fams : Array (Expr × Nat × Nat)) (s : ByteArray) (i : Nat) (st : St) :
    CoreM St := do
  if i == s.size then return st
  if i > s.size then throwError "the stream is damaged"
  let (k, i) := rd s i
  let (c, i) := rd s i
  let nm := cName P.pre c
  if k == 0 then
    let (j, i) := rd s i
    let some ci := (← getEnv).findAsync? nm | throwError "unknown constant {nm}"
    let f := head P (.const nm []) ci.sig.get.type j
    steps P fams s i {st with forms := st.forms.push f}
  else if k == 1 then
    let t0 ← IO.monoNanosNow
    let (l, i) := rdA s i; let (p, i) := rd s i; let (n, i) := rd s i
    let d := l.size + (if p == 0 then 0 else 1)
    let (facts, i) := nodes s st.forms i n ((Array.range d).map fun j => .bvar (d-1-j))
    let e := facts.back?.getD bad
    let (r, e) := if p == 0 then (P.F, e) else
      let v := st.vars.getD ((p-1)/2) ⟨bad, bad, bad, bad⟩
      if (p-1)%2 == 0 then (v.b, .app v.n (lm v.a e)) else (v.a, .app v.p (lm v.b e))
    let ty := l.foldr (fun l e => ar (litTy st.vars l) e) r
    let val := l.foldr (fun l e => lm (litTy st.vars l) e) e
    let t1 ← IO.monoNanosNow
    addThm nm ty val
    let t2 ← IO.monoNanosNow
    steps P fams s i {st with
      hints := st.hints + n, lemmas := st.lemmas + 1, tBuild := st.tBuild + (t1 - t0), tLemma := st.tLemma + (t2 - t1)}
  else
    let t0 ← IO.monoNanosNow
    let (l, i) := rdA s i
    let (f, i) := rd s i
    let (h, np, nc) := fams.getD f (bad, 0, 0)
    let (xs, i) := rdN s i np #[]
    addThm nm (l.foldr (fun l e => ar (litTy st.vars l) e) P.F)
      (rfls (xs.foldl (fun e x => .app e (.lit (.natVal x))) h) nc)
    let t1 ← IO.monoNanosNow
    steps P fams s i {st with inputs := st.inputs + 1, tInput := st.tInput + (t1 - t0)}

/-- `sat_part P [families] "stream"` -/
elab "sat_part " x:ident " [" fs:ident,* "] " t:str : command => do
  let pre ← resolveProb x.getId
  let s := (t.getString.replace "\n" "").toUTF8
  liftTermElabM <| withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o 0) 1000000) false) do
    let t0 ← IO.monoMsNow
    let P ← getProb pre
    let fams ← fs.getElems.mapM fun f => famOf pre f.getId
    let .inductInfo iv ← getConstInfo P.iota.constName! | throwError "the type of variables must be an inductive type"
    let ctors ← iv.ctors.toArray.mapM fun c => do
      let .ctorInfo cv ← getConstInfo c | throwError "constructor expected"
      return (Expr.const c [], cv.numFields)
    let (nv, i) := rd s 0
    let (vars, i) ← rdVars P ctors s i nv #[]
    let t1 ← IO.monoMsNow
    let st ← steps P fams s i {vars}
    let t2 ← IO.monoMsNow
    logInfo m!"{st.lemmas} derived clauses, {st.hints} hints: build {st.tBuild/1000000} ms, check {st.tLemma/1000000} ms; \
      {st.inputs} input clauses: {st.tInput/1000000} ms; {nv} variables: {t1-t0} ms; total {t2-t0} ms"

/-- `sat_end P thm c`: the theorem `thm : ∀ V, ¬ Inp V` from constant number `c`. -/
elab "sat_end " x:ident n:ident c:num : command => do
  let pre ← resolveProb x.getId
  let nm := (← getCurrNamespace) ++ n.getId
  liftTermElabM do
    let P ← getProb pre
    let val := mkApp3 (.const ``SatKernel.finish []) P.iota P.inp (.const (cName pre c.getNat) [])
    addDecl (.thmDecl {name := nm, levelParams := [], type := ← inferType val, value := val})

end SatKernel
