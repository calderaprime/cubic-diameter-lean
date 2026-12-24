module
import all Lean.Environment
import Lean.Util.FoldConsts
import Lean.Util.Path
import all Lean.Util.CollectAxioms
import all Lean.OriginalConstKind
open Lean Std

/-!
# satck2 (satck, reading one part at a time): refutations of `SatKernel` checked in one native process

`satck BASE_MODULE PART.lean ...` reads the text of the commands `sat_rup` (the files `Part0.lean`, `Part1.lean`, ... of one
refutation, in order), builds the same theorems as `SatKernelRup.lean` and sends each of them to Lean's kernel (`Kernel.Environment.addDeclCore`).
A theorem that the kernel accepted is kept as its statement only, and dropped after its last use.
-/

/-! ## The environment -/

/-- Constants of the modules below, taken from their public compiled files (as `import` does). -/
structure Mods where
  index : HashMap Name (Nat × Nat) := {}
  data : Array ModuleData := #[]
  axs : HashMap Name (Array Name) := {}      -- recorded axioms of each exported declaration

def loadMods (root : Name) : IO (Mods × Nat) := do
  let mut todo := #[root]
  let mut seen : HashSet Name := {}
  let mut M : Mods := {}
  let mut nc := 0
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    let (d, _) ← readModuleData (← findOLean m)
    let k := M.data.size
    let ⟨index, data, axs⟩ := M
    let mut index := index
    for h : i in [0:d.constNames.size] do index := index.insertIfNew d.constNames[i] (k, i)
    nc := nc + d.constNames.size
    M := ⟨index, data.push d, axs⟩
    for i in d.imports do if (i.isExported || !d.isModule) && !i.isMeta then todo := todo.push i.module
  return (M, nc)

def Mods.find? (M : Mods) (n : Name) : Option ConstantInfo :=
  match M.index[n]? with
  | some (k, i) => (M.data[k]!).constants[i]?
  | none => none

/-- `ns` and everything they refer to. -/
partial def closure (M : Mods) (ns : Array Name) : Except String (HashMap Name ConstantInfo) := do
  let mut todo := ns
  let mut r : HashMap Name ConstantInfo := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if r.contains n then continue
    let some ci := M.find? n | throw s!"unknown constant {n}"
    r := r.insert n ci
    todo := todo ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    match ci with
    | .inductInfo v => todo := todo ++ v.ctors.toArray ++ v.all.toArray |>.push (mkRecName n)
    | .ctorInfo v => todo := todo.push v.induct
    | .recInfo v => for u in v.rules do todo := todo ++ u.rhs.getUsedConstants
    | .quotInfo _ => todo := todo ++ #[``Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]
    | _ => pure ()
  return r

/-- The kernel environment; `map` holds every constant (imported ones as in their public files, checked theorems as statements). -/
@[inline] def withConsts (e : Kernel.Environment) (map : HashMap Name ConstantInfo) : Kernel.Environment :=
  { e with constants := { stage₁ := false, map₁ := map, map₂ := {} }, quotInit := true }

/-! ## The text -/

/-- the characters of the text, as numbers; line ends are left out -/
def digits (s : ByteArray) (a b : Nat) : ByteArray := Id.run do
  let mut r := ByteArray.emptyWithCapacity (b - a)
  for i in [a:b] do
    let x := s.get! i
    if x != 10 then r := r.push (if x < 92 then x - 35 else x - 36)
  return r

partial def rdSlow (s : ByteArray) (i f x : Nat) : Nat × Nat :=
  let d := if i < s.size then (s.get! i).toNat else 0
  if d < 60 then (x + f * d, i+1) else rdSlow s (i+1) (31*f) (x + f*d)
/-- a number: a digit below 60 ends it -/
@[inline] def rd (s : ByteArray) (i : Nat) : Nat × Nat :=
  let d := if i < s.size then (s.get! i).toNat else 0
  if d < 60 then (d, i+1) else rdSlow s (i+1) 31 d

partial def rdN (s : ByteArray) (i n : Nat) (r : Array Nat) : Array Nat × Nat :=
  if n == 0 || i ≥ s.size then (r, i) else let (x, i) := rd s i; rdN s i (n-1) (r.push x)

structure Part where
  rup : Bool                     -- `sat_rup` (names the clauses of each step) or `sat_part` (names the arguments too)
  prob : Name
  fams : Array Name
  text : ByteArray
  fin : Option (Name × Nat)      -- `sat_end P thm c`

def findSub (s : ByteArray) (p : String) (i : Nat) : Option Nat := Id.run do
  let p := p.toUTF8
  for j in [i : s.size + 1 - p.size] do
    if s.get! j == p.get! 0 then
      let mut ok := true
      for k in [1:p.size] do if s.get! (j+k) != p.get! k then ok := false; break
      if ok then return some j
  return none

def word (s : String) : List String := s.splitOn " " |>.filter (· ≠ "")

/-- Exactly the shape that `tools/audit.py` demands. -/
def readPart (file : System.FilePath) : IO Part := do
  let s ← IO.FS.readBinFile file
  let err {α} (m : String) : IO α := throw <| .userError s!"{file}: {m}"
  let rup := (findSub s "\nsat_rup " 0).isSome
  let some i := findSub s (if rup then "\nsat_rup " else "\nsat_part ") 0 | err "neither sat_rup nor sat_part"
  let some j := findSub s " \"" i | err "no text"
  let some k := findSub s "\"\n" (j+2) | err "no end of the text"
  let head := String.fromUTF8! (s.extract (i+1) j)
  let tail := String.fromUTF8! (s.extract (k+2) s.size)
  let some n := findSub s "\nnamespace " 0 | err "no namespace"
  let some n' := findSub s "\n" (n+11) | err "no namespace"
  let ns := (String.fromUTF8! (s.extract (n+11) n')).trimAscii.toString.toName
  let _ :: x :: fs := word (head.map fun c => if c == '[' || c == ']' || c == ',' then ' ' else c) | err "bad command"
  let mut fin := none
  for l in tail.splitOn "\n" do
    match word l with
    | [] => pure ()
    | ["sat_end", y, t, c] => if y == x && c.isNat then fin := some (ns ++ t.toName, c.toNat!) else err "bad sat_end"
    | ["end", n] => unless n.toName == ns do err "bad end"
    | _ => err s!"unexpected: {l}"
  return { rup, prob := ns ++ x.toName, fams := fs.toArray.map (·.toName), text := digits s (j+2) k, fin }

/-! ## Terms -/

def ar (a b : Expr) : Expr := .forallE `x a b .default
def lm (a b : Expr) : Expr := .lam `x a b .default
def cName (pre : Name) (i : Nat) : Name := .num (.str pre "c") i
def dirName (pre : Name) (k j : Nat) : Name := .num (.num (.str pre "d") k) j
/-- stands for anything a damaged text refers to wrongly; the kernel rejects it -/
def bad : Expr := .const `SatKernel.badReference []

structure Problem where
  pre : Name
  iota : Expr
  inp : Expr
  F : Expr
def Problem.gen (P : Problem) (n : Name) : Expr := mkApp2 (.const n []) P.iota P.inp

/-- constant, number of parameters, number of conditions of a clause family -/
def famOf (map : HashMap Name ConstantInfo) (nm : Name) : IO (Expr × Nat × Nat) := do
  let some ci := map[nm]? | throw <| .userError s!"unknown clause family {nm}"
  let rec go (ty : Expr) (p c : Nat) : Nat × Nat :=
    match ty with
    | .forallE _ d b _ =>
      if d.isConstOf ``Nat && c == 0 then go b (p+1) c
      else if d.isAppOfArity ``Eq 3 then go b p (c+1)
      else (p, c)
    | _ => (p, c)
  let (p, c) := go ci.type 0 0
  return (.const nm [], p, c)

def eqReflTrue : Expr := mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``Bool.true [])
def rfls (e : Expr) : Nat → Expr
  | 0 => e
  | n+1 => rfls (.app e eqReflTrue) n

/-! ## The checker -/

structure Counts where
  lemmas : Nat := 0
  hints : Nat := 0
  inputs : Nat := 0
  vars : Nat := 0
  solved : Nat := 0
  nodes : Nat := 0
  tKernel : Nat := 0
  tInput : Nat := 0
  tVars : Nat := 0

/-- State, mutable. Literal `2 i + s` is variable `i` (`s = 0`: the literal; `s = 1`: its opposite). -/
structure S where
  env : Kernel.Environment                       -- without constants
  map : IO.Ref (HashMap Name ConstantInfo)
  cnt : IO.Ref Counts

@[noinline] def kernelError (e : Kernel.Exception) (n : Name) : IO Unit := do
  let m := match e with
    | .unknownConstant _ n => s!"unknown constant {n}"
    | .alreadyDeclared _ n => s!"already declared: {n}"
    | .declTypeMismatch .. => "the proof does not prove the statement"
    | .appTypeMismatch .. => "application type mismatch"
    | .funExpected .. => "function expected"
    | .typeExpected .. => "type expected"
    | .thmTypeIsNotProp .. => "not a proposition"
    | .declHasFVars .. => "free variables"
    | .declHasMVars .. => "metavariables"
    | .other m => m
    | .deepRecursion => "deep recursion"
    | .excessiveMemory => "excessive memory"
    | _ => "other error"
  throw <| .userError s!"the kernel rejects {n}: {m}"

/-- The kernel checks `d`; afterwards the constant `keep` enters the environment. -/
@[inline] def S.check (s : S) (d : Declaration) (n : Name) (keep : ConstantInfo) : IO Unit := do
  -- `map` stays in the reference; the kernel gets an environment that shares it, and returns before `map` is changed
  let env := withConsts s.env (← s.map.get)
  match env.addDeclCore 0 0 d none with
  | .ok _ => pure ()
  | .error e => kernelError e n
  s.map.modify (·.insert n keep)

def S.thm (s : S) (n : Name) (type value : Expr) : IO Unit :=
  s.check (.thmDecl {name := n, levelParams := [], type, value}) n (.axiomInfo {name := n, levelParams := [], type, isUnsafe := false})
def S.prop (s : S) (n : Name) (value : Expr) : IO Unit :=
  let v : DefinitionVal := {name := n, levelParams := [], type := .sort .zero, value, hints := .abbrev, safety := .safe}
  s.check (.defnDecl v) n (.defnInfo v)

/-
Tables of `R` below. By literal: the proposition "it is false" (`ty`), the rule "if not false then true" (`rule`), the proof that it is
false in the current step (`fact`, valid if `stamp` is the number of the step). By number of the constant: the constant (`cst`), its literals
(`lits`; a clause solved for a literal has it last), its solved forms (`hd`), the names of those that are constants (`snames`).
-/

/-- The solved form for the literal at position `j`, from the rules `P.d.k.j`. -/
def solvedForm (P : Problem) (ty rule : Array Expr) (c : Expr) (lits : Array Nat) (j : Nat) : Expr :=
  let l := lits.getD j 0
  let h : Expr := .const (dirName P.pre lits.size j) []
  mkApp4 ((lits.eraseIdxIfInBounds j).foldl (fun e l => .app e (ty.getD l bad)) h) (ty.getD l bad) (ty.getD (l ^^^ 1) bad) (rule.getD l bad) c

/-- Make the solved form for position `j` a theorem `P.s.c.j`. -/
def solvedThm (s : S) (P : Problem) (ty rule : Array Expr) (c : Expr) (lits : Array Nat) (n j : Nat) : IO Name := do
  let nm : Name := .num (.num (.str P.pre "s") n) j
  let l := lits.getD j 0
  let o := lits.eraseIdxIfInBounds j
  let k := lits.size
  let e := (List.range k).foldl (fun e i => .app e (.bvar (if i < j then k-1-i else if i == j then 0 else k-i))) c
  s.thm nm (o.foldr (fun l e => ar (ty.getD l bad) e) (ty.getD (l ^^^ 1) bad))
    (o.foldr (fun l e => lm (ty.getD l bad) e) (.app (rule.getD l bad) (lm (ty.getD l bad) e)))
  s.cnt.modify fun n => { n with solved := n.solved + 1 }
  return nm

/-- the first literal that is not known to be false -/
partial def scan (lits stamp : Array Nat) (cur j : Nat) : Nat :=
  if h : j < lits.size then
    if stamp.getD lits[j] 0 == cur then scan lits stamp cur (j+1) else j
  else j

/-- `e` applied to the proofs that the literals from position `j` on are false, except the one at position `un` -/
partial def apps (lits : Array Nat) (stamp : Array Nat) (fact : Array Expr) (cur un j : Nat) (e : Expr) : Expr :=
  if h : j < lits.size then
    if j == un then apps lits stamp fact cur un (j+1) e
    else
      let l := lits[j]
      apps lits stamp fact cur un (j+1) (.app e (if stamp.getD l 0 == cur then fact.getD l bad else bad))
  else e

/-- Unit propagation through `n` clauses; the last one must be false, its proof of the goal is the result. -/
partial def propagate (P : Problem) (ty rule cst : Array Expr) (lits : Array (Array Nat)) (own : Array Nat)
    (s : ByteArray) (cur i n : Nat) (fact : Array Expr) (stamp : Array Nat) (hd : Array (Array Expr)) (e : Expr) :
    Expr × Nat × Array Expr × Array Nat × Array (Array Expr) :=
  if n == 0 || i ≥ s.size then (e, i, fact, stamp, hd) else
    let (t, i) := rd s i
    let c := own.getD t 0
    let ls := lits.getD c #[]
    let un := scan ls stamp cur 0
    if un == ls.size then
      propagate P ty rule cst lits own s cur i (n-1) fact stamp hd (apps ls stamp fact cur un 0 (cst.getD c bad))
    else
      let l := ls.getD un 0 ^^^ 1
      let h := (hd.getD c #[]).getD un bad
      if h == bad then
        let h := solvedForm P ty rule (cst.getD c bad) ls un
        let f := apps ls stamp fact cur un 0 h
        let hd := hd.modify c fun a => (if a.size == 0 then Array.replicate ls.size bad else a).setIfInBounds un h
        propagate P ty rule cst lits own s cur i (n-1) (fact.setIfInBounds l f) (stamp.setIfInBounds l cur) hd bad
      else
        propagate P ty rule cst lits own s cur i (n-1) (fact.setIfInBounds l (apps ls stamp fact cur un 0 h)) (stamp.setIfInBounds l cur) hd bad

/-- what the start of a part's text says -/
structure Head where
  vars : Array (Nat × Option (Nat × Array Nat))   -- global number; constructor and arguments of a new variable
  start : Nat                                      -- number of the first new constant
  tab : Array (Nat × Nat)                          -- constant and mask of solved forms
  pos : Nat

def readHead (p : Part) (ctors : Array (Expr × Nat)) : IO Head := do
  let s := p.text
  let (nv, i₀) := rd s 0
  let mut i := i₀
  let mut vars := #[]
  for _ in [0:nv] do
    if i ≥ s.size then break
    let (g, i1) := rd s i
    let (new, i1) := rd s i1
    if g > 100000000 then throw <| .userError "the text is damaged"
    i := i1
    if new == 1 then
      let (c, i1) := rd s i
      let (xs, i2) := rdN s i1 (ctors.getD c (bad, 0)).2 #[]
      i := i2
      vars := vars.push (g, some (c, xs))
    else vars := vars.push (g, none)
  if !p.rup then return ⟨vars, 0, #[], i⟩
  let (c₀, i1) := rd s i
  let (nt, i1) := rd s i1
  let (tb, i1) := rdN s i1 (2*nt) #[]
  let mut tab := #[]
  for t in [0:tb.size/2] do
    let r := tb.getD (2*t) 0
    tab := tab.push (if r % 2 == 1 then c₀ - 1 - r/2 else c₀ + r/2, tb.getD (2*t+1) 0)
  return ⟨vars, c₀, tab, i1⟩

def grow {α} (a : Array α) (n : Nat) (x : α) : Array α := if a.size < n then a ++ Array.replicate (n - a.size) x else a

/-- Make the solved forms that the mask asks for theorems (if an earlier part has not done it). -/
def forms (s : S) (P : Problem) (ty rule : Array Expr) (c : Expr) (lits : Array Nat) (n mask : Nat) (hd : Array Expr) (sn : Array Name) :
    IO (Array Expr × Array Name) := do
  let k := lits.size
  let mut hd := hd
  let mut sn := sn
  for j in [0:k] do
    if mask.testBit j && ((hd.getD j bad) == bad || !(hd.getD j bad).isConst) then
      if hd.size == 0 then hd := Array.replicate k bad
      let nm ← solvedThm s P ty rule c lits n j
      hd := hd.set! j (.const nm [])
      sn := sn.push nm
  return (hd, sn)

/-- Mutable tables; every change goes through `modify`, so nothing is copied. -/
structure R where
  ty : IO.Ref (Array Expr)
  rule : IO.Ref (Array Expr)
  fact : IO.Ref (Array Expr)
  stamp : IO.Ref (Array Nat)
  cst : IO.Ref (Array Expr)
  lits : IO.Ref (Array (Array Nat))
  hd : IO.Ref (Array (Array Expr))
  snames : IO.Ref (Array (Array Name))

def R.new : IO R := return ⟨← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[], ← IO.mkRef #[]⟩

/-- One derived clause: the hypotheses `l` (and the pivot `p`), then `n` clauses. -/
@[noinline] def derive (P : Problem) (r : R) (own : Array Nat) (text : ByteArray) (cur i n : Nat) (l : Array Nat) (p : Option Nat) : IO (Expr × Nat) := do
  let d := l.size + (if p.isNone then 0 else 1)
  r.fact.modify fun fact => Id.run do
    let mut fact := fact
    let mut j := d
    for x in l do
      j := j - 1
      fact := fact.setIfInBounds x (.bvar j)
    if let some x := p then fact := fact.setIfInBounds x (.bvar 0)
    return fact
  r.stamp.modify fun stamp => Id.run do
    let mut stamp := stamp
    for x in l do stamp := stamp.setIfInBounds x cur
    if let some x := p then stamp := stamp.setIfInBounds x cur
    return stamp
  let fact ← r.fact.swap #[]
  let stamp ← r.stamp.swap #[]
  let hd ← r.hd.swap #[]
  let (e, i, fact, stamp, hd) := propagate P (← r.ty.get) (← r.rule.get) (← r.cst.get) (← r.lits.get) own text cur i n fact stamp hd bad
  r.fact.set fact
  r.stamp.set stamp
  r.hd.set hd
  return (e, i)

/-- The variables of a part: names for the new ones, and the literals behind the numbers the text uses. -/
def variables (s : S) (P : Problem) (ctors : Array (Expr × Nat)) (H : Head) (T : R) : IO (Array Nat) := do
  let t0 ← IO.monoNanosNow
  let nm (x : String) (g : Nat) : Name := .num (.str P.pre x) g
  let mut loc : Array Nat := #[]      -- literals of the part ↦ literals
  for (g, new) in H.vars do
    loc := (loc.push (2*g)).push (2*g+1)
    if let some (c, xs) := new then
      let x := xs.foldl (fun e x => .app e (.lit (.natVal x))) (ctors.getD c (bad, 0)).1
      let a : Expr := .const (nm "a" g) []; let b : Expr := .const (nm "b" g) []
      s.prop (nm "a" g) (.app (P.gen `SatKernel.a) x)
      s.prop (nm "b" g) (.app (P.gen `SatKernel.b) x)
      s.thm (nm "n" g) (ar (ar a P.F) b) (.app (P.gen `SatKernel.mkB) x)
      s.thm (nm "p" g) (ar (ar b P.F) a) (.app (P.gen `SatKernel.mkA) x)
      s.cnt.modify fun n => { n with vars := n.vars + 1 }
      T.ty.modify fun ty => ((grow ty (2*g+2) bad).set! (2*g) a).set! (2*g+1) b
      T.rule.modify fun rule => ((grow rule (2*g+2) bad).set! (2*g) (.const (nm "n" g) [])).set! (2*g+1) (.const (nm "p" g) [])
      T.fact.modify fun fact => grow fact (2*g+2) bad
      T.stamp.modify fun stamp => grow stamp (2*g+2) 0
  let t1 ← IO.monoNanosNow
  s.cnt.modify fun n => { n with tVars := n.tVars + (t1 - t0) }
  return loc

/-! `sat_part`, as in `SatKernel.lean` -/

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
def head (P : Problem) (c ty : Expr) (j : Nat) : Expr × Nat :=
  let D := doms ty #[]
  if j == 0 then (c, D.size) else
    match D.getD (j-1) bad with
    | A@(.const (.num (.str _ s) i) _) =>
      let v (x : String) : Expr := .const (.num (.str P.pre x) i) []
      let h : Expr := .const (dirName P.pre D.size (j-1)) []
      (mkApp4 ((D.eraseIdxIfInBounds (j-1)).foldl .app h) A (if s == "a" then v "b" else v "a") (if s == "a" then v "n" else v "p") c, D.size - 1)
    | _ => (bad, 0)

def checkPlain (s : S) (P : Problem) (ctors : Array (Expr × Nat)) (p : Part) (H : Head) (T : R) : IO Unit := do
  let fams ← p.fams.mapM fun f => do famOf (← s.map.get) ((.str P.pre "fam") ++ f)
  let text := p.text
  let loc ← variables s P ctors H T
  let ty ← T.ty.get
  let rule ← T.rule.get
  let tyOf (l : Nat) : Expr := ty.getD (loc.getD l 0) bad
  let mut forms : Array (Expr × Nat) := #[]
  let mut i := H.pos
  while i < text.size do
    let (k, i1) := rd text i
    let (c, i1) := rd text i1
    let nm := cName P.pre c
    if k == 0 then
      let (j, i2) := rd text i1
      let some ci := (← s.map.get)[nm]? | throw <| .userError s!"unknown constant {nm}"
      forms := forms.push (head P (.const nm []) ci.type j)
      i := i2
      continue
    let (nl, i1) := rd text i1
    let (l, i1) := rdN text i1 nl #[]
    if k == 1 then
      let (p, i1) := rd text i1; let (n, i1) := rd text i1
      let d := l.size + (if p == 0 then 0 else 1)
      let (facts, i2) := nodes text forms i1 n ((Array.range d).map fun j => .bvar (d-1-j))
      i := i2
      let e := facts.back?.getD bad
      let (r, e) := if p == 0 then (P.F, e) else (tyOf ((p-1) ^^^ 1), .app (rule.getD (loc.getD (p-1) 0) bad) (lm (tyOf (p-1)) e))
      s.thm nm (l.foldr (fun l e => ar (tyOf l) e) r) (l.foldr (fun l e => lm (tyOf l) e) e)
      s.cnt.modify fun m => { m with hints := m.hints + n, lemmas := m.lemmas + 1 }
    else
      let (f, i1) := rd text i1
      let (h, np, nc) := fams.getD f (bad, 0, 0)
      let (xs, i2) := rdN text i1 np #[]
      i := i2
      s.thm nm (l.foldr (fun l e => ar (tyOf l) e) P.F)
        (rfls (xs.foldl (fun e x => .app e (.lit (.natVal x))) h) nc)
      s.cnt.modify fun m => { m with inputs := m.inputs + 1 }
  if i != text.size then throw <| .userError "the text is damaged"

/-- `sat_rup`, as in `SatKernelRup.lean` -/
def checkPart (s : S) (P : Problem) (ctors : Array (Expr × Nat)) (p : Part) (H : Head) (last : Array Nat) (no : Nat) (T : R) : IO Unit := do
  let fams ← p.fams.mapM fun f => do famOf (← s.map.get) ((.str P.pre "fam") ++ f)
  let text := p.text
  let loc ← variables s P ctors H T
  let ty ← T.ty.get
  let rule ← T.rule.get
  let tyOf (l : Nat) : Expr := ty.getD l bad
  -- the clauses used here
  let own := H.tab.map (·.1)
  let mut maskOf : HashMap Nat Nat := {}
  for (c, mask) in H.tab do
    if c < H.start then
      if mask != 0 then
        let h ← T.hd.modifyGet fun a => (a.getD c #[], a.setIfInBounds c #[])
        let sn ← T.snames.modifyGet fun a => (a.getD c #[], a.setIfInBounds c #[])
        let (h, sn) ← forms s P ty rule ((← T.cst.get).getD c bad) ((← T.lits.get).getD c #[]) c mask h sn
        T.hd.modify (·.setIfInBounds c h)
        T.snames.modify (·.setIfInBounds c sn)
    else maskOf := maskOf.insert c mask
  -- steps
  let mut i := H.pos
  let mut c := H.start
  if c != (← T.cst.get).size then throw <| .userError "the parts do not fit together"
  while i < text.size do
    let (k, i1) := rd text i
    let (nl, i1) := rd text i1
    let (l, i1) := rdN text i1 nl #[]
    let l := l.map fun x => loc.getD x 0
    let cn := cName P.pre c
    let ce : Expr := .const cn []
    let mut ls := l
    let mut dir := false
    if k % 2 == 1 then
      let (p₁, i1) := rd text i1
      let p := if p₁ == 0 then none else some (loc.getD (p₁-1) 0)
      if let some x := p then
        ls := l.push x
        dir := true
      let (e, i2) ← derive P T own text (c+1) i1 (k/2) l p
      i := i2
      let (r, e) := match p with
        | none => (P.F, e)
        | some x => (tyOf (x ^^^ 1), .app (rule.getD x bad) (lm (tyOf x) e))
      let type := l.foldr (fun l e => ar (tyOf l) e) r
      let val := l.foldr (fun l e => lm (tyOf l) e) e
      let t0 ← IO.monoNanosNow
      s.thm cn type val
      let t1 ← IO.monoNanosNow
      s.cnt.modify fun n => { n with hints := n.hints + k/2, lemmas := n.lemmas + 1, tKernel := n.tKernel + (t1 - t0) }
    else
      let (h, np, nc) := fams.getD (k/2) (bad, 0, 0)
      let (xs, i2) := rdN text i1 np #[]
      i := i2
      let t0 ← IO.monoNanosNow
      s.thm cn (l.foldr (fun l e => ar (tyOf l) e) P.F)
        (rfls (xs.foldl (fun e x => .app e (.lit (.natVal x))) h) nc)
      let t1 ← IO.monoNanosNow
      s.cnt.modify fun n => { n with inputs := n.inputs + 1, tInput := n.tInput + (t1 - t0) }
    if last.getD c 0 != 0 then
      T.cst.modify (·.push ce); T.lits.modify (·.push ls)
      -- a clause that was stored solved for its last literal needs no rule for it
      let h₀ : Array Expr := if dir then (Array.replicate ls.size bad).set! (ls.size - 1) ce else #[]
      let mask := maskOf.getD c 0
      let (h, sn) ← if mask == 0 then pure (h₀, #[]) else forms s P ty rule ce ls c mask h₀ #[]
      T.hd.modify (·.push h); T.snames.modify (·.push sn)
    else
      s.map.modify (·.erase cn)
      T.cst.modify (·.push bad); T.lits.modify (·.push #[]); T.hd.modify (·.push #[]); T.snames.modify (·.push #[])
    c := c + 1
  if i != text.size then throw <| .userError "the text is damaged"
  -- forget what is not used later
  for (c', _) in H.tab do
    if last.getD c' 0 ≤ no + 1 then
      if ((← T.cst.get).getD c' bad) != bad then
        s.map.modify (·.erase (cName P.pre c'))
        for n in (← T.snames.get).getD c' #[] do s.map.modify (·.erase n)
        T.cst.modify (·.setIfInBounds c' bad); T.lits.modify (·.setIfInBounds c' #[])
        T.hd.modify (·.setIfInBounds c' #[]); T.snames.modify (·.setIfInBounds c' #[])

def memMB : IO String := do
  let t ← IO.FS.readFile "/proc/self/smaps_rollup"
  let g (k : String) : Nat := (t.splitOn "\n").foldl (fun r l => if l.startsWith k then r + ((word l).getD 1 "0").toNat! else r) 0
  return s!"private {g "Private" / 1024} MB (dirty {g "Private_Dirty" / 1024})"

def initPath : IO Unit := do
  searchPathRef.set ((← IO.getEnv "LEAN_PATH").getD "" |> System.SearchPath.parse |>.append [(← findSysroot) / "lib" / "lean"])

/-- The axioms used by the constants `ns` of the modules below, as recorded when those were compiled. -/
unsafe def axiomsOf (M : Mods) (map : HashMap Name ConstantInfo) : IO (Array Name) := do
  let mut known : HashMap Name (Array Name) := {}
  for d in M.data do
    if let some (_, es) := d.entries.find? (·.1 == exportedAxiomsExt.name) then
      let es : Array (Name × Array Name) := unsafeCast es
      for (n, a) in es do if map.contains n then known := known.insert n a
  let mut r : NameSet := {}
  for (n, ci) in map do
    match known[n]?, ci with
    | some a, _ => for x in a do r := r.insert x
    | none, .axiomInfo _ => r := r.insert n
    | none, _ => pure ()       -- everything it refers to is in `map` too
  return r.toArray.qsort Name.lt

/-- The compiled files of a module with the theorem `n` alone. The public file has its statement, as usual. The private file has
`n := finish ...` with a reference to the last derived clause, which is not stored: so modules above can be compiled and replayed,
but `leanchecker` rejects this module itself (unknown constant), as it must: the refutation was checked here and is not in the file. -/
unsafe def writeResult (file : System.FilePath) (mod base n : Name) (type value : Expr) (axs : Array Name) : IO Unit := do
  let ax : Array (Name × Array Name) := #[(n, axs)]
  let kd : Array (Name × ConstantKind) := #[(n, .thm)]
  let d : ModuleData := {
    isModule := true
    imports := #[{module := `Init}, {module := base}]
    constNames := #[n]
    constants := #[.axiomInfo {name := n, levelParams := [], type, isUnsafe := false}]
    extraConstNames := #[]
    entries := #[(exportedAxiomsExt.name, unsafeCast ax), (privateConstKindsExt.name, unsafeCast kd)] }
  let p : ModuleData := { d with constants := #[.thmInfo {name := n, levelParams := [], type, value}] }
  saveModuleDataParts mod #[(file, d), (OLeanLevel.server.adjustFileName file, d), (OLeanLevel.private.adjustFileName file, p)]

/-- `satck -stub FILE.olean MODULE BASE_MODULE PROBLEM THEOREM`: a module that ASSUMES the theorem (as an axiom, in every part of the file), for
exporting the modules above the refutations to another kernel. `#print axioms` shows it by name. -/
unsafe def stub (file mod base prob thm : String) : IO UInt32 := do
  let (M, _) ← loadMods base.toName
  let some inpC := M.find? (.str prob.toName "inp") | throw <| .userError s!"unknown problem {prob}"
  let .app (.app (.app _ ty) inp) _ := inpC.type | throw <| .userError "bad problem"
  let .forallE _ (.forallE _ iota _ _) _ _ := ty | throw <| .userError "bad problem"
  let some fin := M.find? `SatKernel.finish | throw <| .userError "no SatKernel.finish"
  let .forallE _ _ (.forallE _ _ (.forallE _ _ rty _) _) _ := fin.type | throw <| .userError "unexpected type of SatKernel.finish"
  let n := thm.toName
  let ax : Array (Name × Array Name) := #[(n, #[n])]
  let d : ModuleData := {
    isModule := true
    imports := #[{module := `Init}, {module := base.toName}]
    constNames := #[n]
    constants := #[.axiomInfo {name := n, levelParams := [], type := rty.instantiateRev #[iota, inp, bad], isUnsafe := false}]
    extraConstNames := #[]
    entries := #[(exportedAxiomsExt.name, unsafeCast ax)] }
  saveModuleDataParts mod.toName #[(file, d), (OLeanLevel.server.adjustFileName file, d), (OLeanLevel.private.adjustFileName file, d)]
  return 0

unsafe def run (args : List String) : IO UInt32 := do
  if let ["-stub", f, m, b, p, t] := args then
    initPath
    return ← stub f m b p t
  let (out?, args) := match args with
    | "-o" :: f :: m :: r => (some (f, m.toName), r)
    | r => (none, r)
  let base :: files := args | IO.eprintln "usage: satck [-o FILE.olean MODULE] BASE_MODULE PART.lean ..."; return 2
  let t0 ← IO.monoMsNow
  initPath
  -- first reading: everything but the texts
  let parts ← files.toArray.mapM fun (f : String) => do return { (← readPart f) with text := .empty }
  let some p₀ := parts[0]? | IO.eprintln "no parts"; return 2
  for p in parts do
    unless p.prob == p₀.prob do throw <| .userError "parts of different problems"
    unless p.rup == p₀.rup do throw <| .userError "parts of different kinds"
  let (M, nc) ← loadMods base.toName
  let pre := p₀.prob
  let some inpC := M.find? (.str pre "inp") | throw <| .userError s!"unknown problem {pre}"
  let .app (.app (.app _ ty) inp) _ := inpC.type | throw <| .userError "bad problem"
  let .forallE _ (.forallE _ iota _ _) _ _ := ty | throw <| .userError "bad problem"
  let P : Problem := { pre, iota, inp, F := .const (.str pre "F") [] }
  let mut roots : Array Name := #[``Eq.refl, ``Bool.true, ``Nat, ``Not, .str pre "F", iota.constName!, inp.constName!] ++
    #[`F, `a, `b, `mkA, `mkB, `finish].map (`SatKernel ++ ·)
  for k in [1:9] do for j in [0:k] do roots := roots.push (dirName pre k j)
  for p in parts do for f in p.fams do roots := roots.push ((.str pre "fam") ++ f)
  let map ← IO.ofExcept <| closure M roots
  let some (.inductInfo iv) := map[iota.constName!]? | throw <| .userError "the type of variables must be an inductive type"
  let mut ctors := #[]
  for c in iv.ctors do
    let some (.ctorInfo v) := map[c]? | throw <| .userError "constructor expected"
    ctors := ctors.push (Expr.const c [], v.numFields)
  let axs ← axiomsOf M map
  let e ← mkEmptyEnvironment
  let nb := map.size
  let nm := M.data.size
  let s : S := { env := e.toKernelEnv, map := ← IO.mkRef map, cnt := ← IO.mkRef {} }
  IO.println s!"{pre}: {parts.size} parts; base: {nb} of {nc} constants in {nm} modules; {← memMB}"
  -- second reading: the last use of every constant, as number of the part plus one (`0`: never used)
  let mut last : Array Nat := #[]
  let mut k₀ := 0
  for f in files do
    let H ← readHead (← readPart f) ctors
    for (c, _) in H.tab do
      if c > 1000000000 then throw <| .userError "the text is damaged"
      last := (grow last (c+1) 0).set! c (k₀ + 1)
    k₀ := k₀ + 1
  let fin? := parts.back?.bind (·.fin)
  if let some (_, c) := fin? then
    if c > 1000000000 then throw <| .userError "the text is damaged"
    last := (grow last (c+1) 0).set! c (parts.size + 1)
  let T ← R.new
  let mut k := 0
  let t1 ← IO.monoMsNow
  for p₁ in parts, f in files do
    -- third reading: the text is checked now; what was read from it before must be the same
    let p ← readPart f
    unless p.prob == pre && p.rup == p₀.rup && p.fams == p₁.fams && p.fin == p₁.fin do throw <| .userError s!"{f} has changed"
    let H ← readHead p ctors
    let n₀ ← s.cnt.get
    let t0 ← IO.monoMsNow
    if p.rup then checkPart s P ctors p H last k T else checkPlain s P ctors p H T
    let n ← s.cnt.get
    let t1 ← IO.monoMsNow
    IO.println s!"part {k}: {n.lemmas - n₀.lemmas} lemmas, {n.hints - n₀.hints} hints, {n.inputs - n₀.inputs} inputs, {n.vars - n₀.vars} variables, {n.solved - n₀.solved} solved: {t1 - t0} ms (kernel: lemmas {(n.tKernel - n₀.tKernel)/1000000}, inputs {(n.tInput - n₀.tInput)/1000000}; variables {(n.tVars - n₀.tVars)/1000000}); constants {(← s.map.get).size}; {← memMB}"
    (← IO.getStdout).flush
    k := k + 1
  let some (thmName, cfin) := fin? | throw <| .userError "the last part has no sat_end: nothing is proved"
  -- the result: `finish : F Inp → ∀ V, ¬ Inp V`
  let some fin := (← s.map.get)[`SatKernel.finish]? | throw <| .userError "no SatKernel.finish"
  let c := Expr.const (cName pre cfin) []
  let .forallE _ _ (.forallE _ _ (.forallE _ _ rty _) _) _ := fin.type | throw <| .userError "unexpected type of SatKernel.finish"
  let rty := rty.instantiateRev #[iota, inp, c]
  let val := mkApp3 (.const `SatKernel.finish []) iota inp c
  s.thm thmName rty val
  let t2 ← IO.monoMsNow
  let n ← s.cnt.get
  IO.println s!"{thmName}: accepted; {n.lemmas} lemmas, {n.hints} hints, {n.inputs} inputs, {n.vars} variables: {t2 - t0} ms (start {t1 - t0})"
  IO.println s!"axioms: {axs.toList}"
  if let some (f, m) := out? then writeResult f m base.toName thmName rty val axs
  return 0

public unsafe def main (args : List String) : IO UInt32 := do
  try run args catch e => IO.eprintln s!"REJECTED: {e}"; return 1
