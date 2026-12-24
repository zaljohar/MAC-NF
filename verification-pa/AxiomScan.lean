import PAProof
import MacAndNF
import Lean.Util.CollectAxioms
open Lean Elab Command

run_cmd do
  let projectModules := ((← IO.FS.readFile "verification-pa/modules.txt").splitOn "\n").toArray
  let env ← getEnv
  for m in projectModules do
    unless m == "" || (env.header.moduleNames.map (·.toString)).contains m do
      throwError "Module not loaded: {m}"
  let allowed : Array String := #["propext", "Classical.choice", "Quot.sound"]
  let mut safeCount : Nat := 0
  let mut compilerCount : Nat := 0
  let mut theoremCount : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if projectModules.contains env.header.moduleNames[idx.toNat]!.toString then
        if info.isUnsafe || info.isPartial then
          compilerCount := compilerCount + 1
          continue
        safeCount := safeCount + 1
        if info.isTheorem then
          theoremCount := theoremCount + 1
        match info with
        | .axiomInfo _ => throwError "Custom axiom in project: {name}"
        | _ => pure ()
        for ax in (← Lean.collectAxioms name) do
          unless allowed.contains ax.toString do
            throwError "Unexpected axiom {ax} in {name}"
          unless used.contains ax do
            used := used.push ax
  logInfo m!"SAFE_DECLARATIONS={safeCount}"
  logInfo m!"COMPILER_ARTIFACTS={compilerCount}"
  logInfo m!"THEOREMS={theoremCount}"
  logInfo m!"AXIOMS={used.qsort Name.lt |>.toList}"
  logInfo "ALL_PROJECT_AXIOMS_PASS"
