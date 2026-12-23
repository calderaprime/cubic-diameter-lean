module

public import LeapsInBounds.Proofs.SatKernel
public meta import LeapsInBounds.Proofs.SatKernel
public meta import Lean.Elab.Command

/-!
# A shorter text form for the refutations of `SatKernel`

`sat_rup P [families] "…"` does the same as `sat_part` (one theorem `P.c.j` per clause, checked by the kernel), but
its text only names the clauses used in each step ("hints"), in the order of unit propagation; which arguments a
clause gets is found here by propagating again. As before nothing here is trusted: a wrong text or a mistake in
this file gives a term that the kernel rejects.

The text is a list of numbers (see `SatKernel.rd`):
* the table of variables, as for `sat_part`;
* the number `c₀` of the first new constant, then the clauses used in this part, most used first: for each the
  number of its constant (`2 i` for `c₀ + i`, `2 i + 1` for `c₀ - 1 - i`) and a bit mask of the literals for which
  the solved form of the clause becomes a theorem `P.s.c.j` of its own;
* the steps; each makes the next constant: `2 n + 1`, literals, pivot, `n` clauses (positions in the table) for a
  derived clause; `2 f`, literals, parameters for an instance of clause family `f`.
-/

public meta section

namespace SatKernel
open Lean Meta Elab Command

private def ar (a b : Expr) : Expr := .forallE `x a b .default
private def lm (a b : Expr) : Expr := .lam `x a b .default
private def addThm (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name, levelParams := [], type, value})
private def badV : VarC := ⟨bad, bad, bad, bad⟩

/-- the type "literal `l` is false" -/
private def ty (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars.getD (l/2) badV; if l%2 == 0 then v.a else v.b
/-- the rule "if `l` is not false then it is true" -/
private def rule (vars : Array VarC) (l : Nat) : Expr :=
  let v := vars.getD (l/2) badV; if l%2 == 0 then v.n else v.p

/-- A clause of the table: its constant, its literals (a clause solved for a literal has that literal last), and
where its solved forms start in the array `hd`. -/
structure Cls where
  c : Expr
  lits : Array Nat
  off : Nat
  deriving Inhabited

structure Tab where
  vars : Array VarC
  loc : Std.HashMap Nat Nat          -- number of a variable ↦ position in `vars`
  cls : Array Cls
  hd : Array Expr                    -- solved forms made so far (`bad`: not yet)
  fact : Array Expr                  -- `fact[l]`: proof that literal `l` is false, valid if `stamp[l]` is the current step
  stamp : Array Nat

def Tab.local (T : Tab) (pre : Name) (g : Nat) : Tab × Nat :=
  match T.loc[g]? with
  | some i => (T, i)
  | none =>
    let ⟨vars, loc, cls, hd, fact, stamp⟩ := T
    let i := vars.size
    (⟨vars.push (VarC.of pre g), loc.insert g i, cls, hd, (fact.push bad).push bad, (stamp.push 0).push 0⟩, i)

/-- Literal of a type `P.a.i` or `P.b.i`; `neg = 1` for its opposite. -/
def Tab.lit (T : Tab) (pre : Name) (t : Expr) (neg : Nat) : Tab × Nat :=
  match t with
  | .const (.num (.str _ s) g) _ => let (T, i) := T.local pre g; (T, 2*i + (if s == "a" then neg else 1 - neg))
  | _ => (T, 0)

/-- The solved form for the literal at position `j`, from the rules `P.d.k.j`. -/
def solved (P : Prob) (vars : Array VarC) (C : Cls) (j : Nat) : Expr :=
  let l := C.lits.getD j 0
  let h : Expr := .const (dirName P.pre C.lits.size j) []
  mkApp4 ((C.lits.eraseIdxIfInBounds j).foldl (fun e l => .app e (ty vars l)) h) (ty vars l) (ty vars (l ^^^ 1)) (rule vars l) C.c

/-- Make the solved form for position `j` a theorem `P.s.c.j` (if an earlier part has not done it). -/
def solvedThm (P : Prob) (vars : Array VarC) (C : Cls) (c j : Nat) : CoreM Expr := do
  let nm : Name := .num (.num (.str P.pre "s") c) j
  unless (← getEnv).contains nm do
    let l := C.lits.getD j 0
    let o := C.lits.eraseIdxIfInBounds j
    let k := C.lits.size
    let e := (List.range k).foldl (fun e i => .app e (.bvar (if i < j then k-1-i else if i == j then 0 else k-i))) C.c
    addThm nm (o.foldr (fun l e => ar (ty vars l) e) (ty vars (l ^^^ 1)))
      (o.foldr (fun l e => lm (ty vars l) e) (.app (rule vars l) (lm (ty vars l) e)))
  return .const nm []

/-- Enter clause number `t` of the table: constant `c` with literals `lits`; `dir`: solved for the last one. -/
def Tab.enter (T : Tab) (P : Prob) (t c mask : Nat) (lits : Array Nat) (dir : Bool) : CoreM Tab := do
  -- take `T` apart at once: a second reference to its arrays would make every change copy them
  let ⟨vars, loc, cls, hd₀, fact, stamp⟩ := T
  let k := lits.size
  let C : Cls := ⟨.const (cName P.pre c) [], lits, hd₀.size⟩
  let mut hd := hd₀
  for j in [0:k] do
    if dir && j + 1 == k then hd := hd.push C.c
    else if mask.testBit j then hd := hd.push (← solvedThm P vars C c j)
    else hd := hd.push bad
  return ⟨vars, loc, cls.set! t C, hd, fact, stamp⟩

/-- Enter a clause from an earlier part; its literals are read off the type of its constant. -/
def Tab.enterOld (T : Tab) (P : Prob) (t c mask : Nat) : CoreM Tab := do
  let some ci := (← getEnv).findAsync? (cName P.pre c) | throwError "unknown constant {cName P.pre c}"
  let rec go (e : Expr) (T : Tab) (r : Array Nat) : Tab × Array Nat × Bool :=
    match e with
    | .forallE _ d b _ => let (T, l) := T.lit P.pre d 0; go b T (r.push l)
    | .const (.num ..) _ => let (T, l) := T.lit P.pre e 1; (T, r.push l, true)
    | _ => (T, r, false)
  let (T, lits, dir) := go ci.sig.get.type T #[]
  T.enter P t c mask lits dir

/-- The arguments for the clause `lits` and the position of a literal that is not false (`lits.size` if all are). -/
partial def scan (lits stamp : Array Nat) (fact : Array Expr) (cur j : Nat) (as : Array Expr) (un : Nat) : Array Expr × Nat :=
  if j < lits.size then
    let l := lits[j]!
    if stamp.getD l 0 == cur then scan lits stamp fact cur (j+1) (as.push (fact.getD l bad)) un
    else scan lits stamp fact cur (j+1) as j
  else (as, un)

/-- Unit propagation through `n` clauses; the last one must be false, its proof of the goal is the result. -/
partial def propagate (P : Prob) (vars : Array VarC) (cls : Array Cls) (s : ByteArray) (cur i n : Nat)
    (fact : Array Expr) (stamp : Array Nat) (hd : Array Expr) (e : Expr) :
    Expr × Nat × Array Expr × Array Nat × Array Expr :=
  if n == 0 || i ≥ s.size then (e, i, fact, stamp, hd) else
    let (t, i) := rd s i
    let C := cls.getD t ⟨bad, #[], 0⟩
    let (as, un) := scan C.lits stamp fact cur 0 #[] C.lits.size
    if un == C.lits.size then propagate P vars cls s cur i (n-1) fact stamp hd (mkAppN C.c as) else
      let l := C.lits.getD un 0 ^^^ 1
      let h := hd.getD (C.off + un) bad
      if h == bad then
        let h := solved P vars C un
        propagate P vars cls s cur i (n-1) (fact.setIfInBounds l (mkAppN h as)) (stamp.setIfInBounds l cur)
          (hd.setIfInBounds (C.off + un) h) bad
      else propagate P vars cls s cur i (n-1) (fact.setIfInBounds l (mkAppN h as)) (stamp.setIfInBounds l cur) hd bad

private def rfls (e : Expr) : Nat → Expr
  | 0 => e
  | n+1 => rfls (.app e (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true []))) n

structure Cnt where
  hints : Nat := 0
  lemmas : Nat := 0
  inputs : Nat := 0
  tBuild : Nat := 0
  tLemma : Nat := 0
  tInput : Nat := 0
  tEnter : Nat := 0

/-- The steps; `own[i]` is the place in the table and the mask of constant `c₀ + i`. -/
partial def rupSteps (P : Prob) (fams : Array (Expr × Nat × Nat)) (own : Array (Option (Nat × Nat))) (c₀ : Nat)
    (s : ByteArray) (i c : Nat) (T : Tab) (n : Cnt) : CoreM Cnt := do
  if i == s.size then return n
  if i > s.size then throwError "the text is damaged"
  let t0 ← IO.monoNanosNow
  let (k, i) := rd s i
  let (l, i) := rdA s i
  let next (T : Tab) (lits : Array Nat) (dir : Bool) : CoreM Tab :=
    match own.getD (c - c₀) none with
    | some (t, mask) => T.enter P t c mask lits dir
    | none => return T
  if k % 2 == 1 then
    let (p, i) := rd s i
    let d := l.size + (if p == 0 then 0 else 1)
    let cur := c - c₀ + 1
    let ⟨vars, loc, cls, hd, f₀, s₀⟩ := T
    let mut fact₀ := f₀
    let mut stamp₀ := s₀
    let mut j := d
    for x in l do
      j := j - 1
      fact₀ := fact₀.setIfInBounds x (.bvar j)
      stamp₀ := stamp₀.setIfInBounds x cur
    if p != 0 then
      fact₀ := fact₀.setIfInBounds (p-1) (.bvar 0)
      stamp₀ := stamp₀.setIfInBounds (p-1) cur
    let (e, i, fact, stamp, hd) := propagate P vars cls s cur i (k/2) fact₀ stamp₀ hd bad
    let (r, e) := if p == 0 then (P.F, e) else (ty vars ((p-1) ^^^ 1), .app (rule vars (p-1)) (lm (ty vars (p-1)) e))
    let type := l.foldr (fun l e => ar (ty vars l) e) r
    let val := l.foldr (fun l e => lm (ty vars l) e) e
    let t1 ← IO.monoNanosNow
    addThm (cName P.pre c) type val
    let t2 ← IO.monoNanosNow
    let T ← next {vars, loc, cls, hd, fact, stamp} (if p == 0 then l else l.push (p-1)) (p != 0)
    let t3 ← IO.monoNanosNow
    let n := {n with hints := n.hints + k/2, lemmas := n.lemmas + 1}
    let n := {n with tEnter := n.tEnter + (t3 - t2)}
    rupSteps P fams own c₀ s i (c+1) T {n with tBuild := n.tBuild + (t1 - t0), tLemma := n.tLemma + (t2 - t1)}
  else
    let (h, np, nc) := fams.getD (k/2) (bad, 0, 0)
    let (xs, i) := rdN s i np #[]
    addThm (cName P.pre c) (l.foldr (fun l e => ar (ty T.vars l) e) P.F)
      (rfls (xs.foldl (fun e x => .app e (.lit (.natVal x))) h) nc)
    let t1 ← IO.monoNanosNow
    let T ← next T l false
    let t2 ← IO.monoNanosNow
    let n := {n with tEnter := n.tEnter + (t2 - t1)}
    rupSteps P fams own c₀ s i (c+1) T {n with inputs := n.inputs + 1, tInput := n.tInput + (t1 - t0)}

/-- `sat_rup P [families] "text"` -/
elab "sat_rup " x:ident " [" fs:ident,* "] " t:str : command => do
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
    let loc := vars.foldl (fun (m : Std.HashMap Nat Nat × Nat) v =>
      (match v.a with | .const (.num _ g) _ => m.1.insert g m.2 | _ => m.1, m.2 + 1)) ({}, 0)
    let t1 ← IO.monoMsNow
    let (c₀, i) := rd s i
    let (nt, i) := rd s i
    let (tb, i) := rdN s i (2*nt) #[]
    let mut T : Tab :=
      ⟨vars, loc.1, Array.replicate nt default, #[], Array.replicate (2*vars.size) bad, Array.replicate (2*vars.size) 0⟩
    let mut own : Array (Option (Nat × Nat)) := #[]
    for t in [0:nt] do
      let r := tb.getD (2*t) 0; let mask := tb.getD (2*t+1) 0
      if r % 2 == 1 then T ← T.enterOld P t (c₀ - 1 - r/2) mask
      else
        if r/2 > s.size then throwError "the text is damaged"
        if own.size ≤ r/2 then own := own ++ Array.replicate (r/2 + 1 - own.size) none
        own := own.set! (r/2) (some (t, mask))
    let t2 ← IO.monoMsNow
    let n ← rupSteps P fams own c₀ s i c₀ T {}
    let t3 ← IO.monoMsNow
    logInfo m!"{n.lemmas} derived clauses, {n.hints} hints: build {n.tBuild/1000000} ms, check {n.tLemma/1000000} ms; \
      {n.inputs} input clauses: {n.tInput/1000000} ms; {nv} variables: {t1-t0} ms; {nt} clauses in the table: {t2-t1} + {n.tEnter/1000000} ms; total {t3-t0} ms"

end SatKernel
