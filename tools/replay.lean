import Lean

/-!
# Replay a module through the kernel, loading what Lean loads to compile it

`lean --run tools/replay.lean Module.Name ...` sends every declaration of each module to the kernel again
(`Lean.Environment.replay`, as `leanchecker` does) on top of its imports, and runs no code of this project.
The one difference from `leanchecker`: that tool also loads the *private* imports of every imported module,
all the way down. Here that would mean all compiled refutations at once (some 65 GB). This loads the direct
imports of the module and what they import publicly, which is what the module was compiled against. The
refutations themselves are replayed by `leanchecker`, module by module (see `tools/build.py`).
-/

open Lean

unsafe def replay (module : Name) : IO Nat := do
  let mFile ← findOLean module
  let sFile := OLeanLevel.server.adjustFileName mFile
  let pFile := OLeanLevel.private.adjustFileName mFile
  let parts ← readModuleDataParts #[mFile, sFile, pFile]
  let some (mod, _) := parts[0]? | throw <| IO.userError s!"cannot read {mFile}"
  let imports := mod.imports.map fun i => { i with isExported := true }
  let (_, s) ← importModulesCore imports (globalLevel := .exported) |>.run
  let env ← finalizeImport s imports {} 0 false false (isModule := true)
  -- the last ("most private") part of the module contains all its declarations
  let some (data, _) := parts.back? | throw <| IO.userError s!"cannot read {pFile}"
  let mut newConstants := {}
  for name in data.constNames, ci in data.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  return data.constants.size

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  for a in args do
    IO.println s!"{a}: {← replay a.toName} declarations accepted by the kernel"
