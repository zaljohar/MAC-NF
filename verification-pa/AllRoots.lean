import LeanExport.Basic
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := "PAProof".toName}, {module := "MacAndNF".toName}] {}
  let projectModules := ((← IO.FS.readFile "verification-pa/modules.txt").splitOn "\n").toArray
  let roots := env.constants.toList.filterMap fun (name, info) => do
    let idx ← env.getModuleIdxFor? name
    if projectModules.contains env.header.moduleNames[idx.toNat]!.toString && !info.isUnsafe && !info.isPartial then some name else none
  IO.eprintln s!"SAFE_ROOTS={roots.length}"
  LeanExport.dumpEnv env (some roots)
