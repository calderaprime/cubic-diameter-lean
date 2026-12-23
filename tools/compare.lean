import Lean

/-!
# Public statements against the statements that were checked

`lean --run tools/compare.lean @LIST` (a file with one module per line) or `... Module ...`

A compiled module has a public part (`.olean`), where a theorem is only its statement (an axiom), and a private part
(`.olean.private`) with the proof. `leanchecker` and `tools/replay.lean` replay the declarations of the private part;
`tools/replay.lean` takes the statements of the modules below from their public parts. This compares, for every module
given, each declaration of the public part with the one of the same name in the private part. Either both have the
same kind and are equal (type, universe parameters and contents), or the public one is an axiom and the private one a
theorem, definition or opaque constant (Lean exports the bodies of definitions that are not marked `@[expose]`, and of
all theorems, only privately) with the same type, universe parameters and safety: the axiom is marked unsafe exactly
when the definition is `unsafe` or `partial`. A name that is missing in the private part, any other difference, and any
axiom declared in a private part are failures (exit code 1).
-/

open Lean

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot" | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor"

/-- may the public declaration `c` stand for the private one `d`? -/
def agrees (c d : ConstantInfo) : Bool :=
  if kind c == kind d then c == d else
  match c with
  | .axiomInfo ax =>
    ax.type == d.type && ax.levelParams == d.levelParams &&
    match d with
    | .thmInfo _ => !ax.isUnsafe
    | .defnInfo v => ax.isUnsafe == (v.safety != .safe)
    | .opaqueInfo v => ax.isUnsafe == v.isUnsafe
    | _ => false
  | _ => false

/-- the number of public declarations of one module by kinds "public->private", and the failures -/
unsafe def compareModule (module : Name) (kinds : Std.HashMap String Nat) :
    IO (Std.HashMap String Nat × Array String) := do
  let f ← findOLean module
  let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
  if parts.size != 3 then throw <| IO.userError s!"{module}: {parts.size} compiled parts, expected 3"
  let some (pub, _) := parts[0]? | throw <| IO.userError s!"{module}: no public part"
  let some (prv, _) := parts.back? | throw <| IO.userError s!"{module}: no private part"
  let mut kinds := kinds
  let mut full : Std.HashMap Name ConstantInfo := {}
  let mut bad : Array String := #[]
  for n in prv.constNames, d in prv.constants do
    full := full.insert n d
    if kind d == "axiom" then bad := bad.push s!"{module}: {n} is an axiom"
  for n in pub.constNames, c in pub.constants do
    match full[n]? with
    | none => bad := bad.push s!"{module}: {n} is not in the private part"
    | some d =>
      let k := s!"{kind c}->{kind d}"
      kinds := kinds.insert k (kinds.getD k 0 + 1)
      unless agrees c d do bad := bad.push s!"{module}: {n} differs (public {kind c}, private {kind d})"
  return (kinds, bad)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut names := args
  if let [a] := args then
    if a.startsWith "@" then
      names := (← IO.FS.lines (a.drop 1).toString).toList.filter (· != "")
  let mut kinds : Std.HashMap String Nat := {}
  let mut failures : Array String := #[]
  for a in names do
    let (k, bad) ← compareModule a.toName kinds
    kinds := k
    failures := failures ++ bad
  for msg in failures.toList.take 30 do IO.println msg
  IO.println s!"compared {names.length} modules, {failures.size} failures, public->private: {kinds.toList}"
  return if failures.isEmpty && !names.isEmpty then 0 else 1
