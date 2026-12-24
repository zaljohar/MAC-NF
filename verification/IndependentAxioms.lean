import MacAndNF
import Lean.Util.CollectAxioms
open Lean Elab Command

run_cmd do
  let projectModules : Array String := #["BoffaF.CompilerBase", "BoffaF.Definitions", "BoffaF.FullNF", "BoffaF.Limit", "BoffaF.OriginalNF", "BoffaF.Separation", "BoffaF.Stratified", "Clauses", "Completeness", "Consistency", "DirectCompiler", "DirectComprehension", "DirectStratification", "DirectTags", "DirectTuples", "DirectUnorderedCore", "ExactMac.GraphLanguage", "ExactMac.GraphLimit", "ExactMac.GraphPositions", "ExactMac.GraphRead", "ExactMac.Internal.Comparison", "ExactMac.Internal.Extend", "ExactMac.Internal.Frames", "ExactMac.Internal.Graph", "ExactMac.Internal.Lift", "ExactMac.Internal.Lower", "ExactMac.Internal.Numbers", "ExactMac.Internal.Record", "ExactMac.Internal.Support", "ExactMac.Internal.Tactic", "ExactMac.Internal.Tail", "ExactMac.Internal.Tower", "ExactMac.Internal.Upper", "ExactMac.Internal.World", "ExactMac.Solution", "ExactMac.Theory", "ExactMac.Typed.Base", "ExactMac.Typed.Binary", "ExactMac.Typed.Infinity", "ExactMac.Typed.Limit", "ExactMac.Typed.Rank", "ExactMac.Typed.Sets", "ExactMac.Typed.Tactic", "ExactMac.Typed.World", "FiveAxiomDirectBasisNE", "Ground", "MacAndNF", "MacLane", "MacToNF", "NFToMac", "Realization", "StrictHomogeneity", "StrictHomogeneity.BoffaFinite", "StrictHomogeneity.BoffaPermutations", "StrictHomogeneity.BoffaSeed", "StrictHomogeneity.BoundedBoffa", "StrictHomogeneity.CardinalTransport", "StrictHomogeneity.CoherentTagged", "StrictHomogeneity.DefinableBijections", "StrictHomogeneity.DefinableMaps", "StrictHomogeneity.Endpoints", "StrictHomogeneity.Equivalence", "StrictHomogeneity.ExactBoffa", "StrictHomogeneity.ExactCTIPH", "StrictHomogeneity.ExactZF", "StrictHomogeneity.FirstOrder", "StrictHomogeneity.Main", "StrictHomogeneity.PureReplacement", "StrictHomogeneity.Recoding", "StrictHomogeneity.ScottBridge", "StrictHomogeneity.SeparationBridge", "StrictHomogeneity.SingleFEndpoint", "StrictHomogeneity.Syntax", "StrictHomogeneity.TaggedPredication", "StrictHomogeneity.Theory", "StrictHomogeneity.Tower", "StrictHomogeneity.TowerConsistency", "StrictHomogeneity.TypedAmbiguity", "StrictHomogeneity.Typing", "StrictHomogeneity.WeakBoffa", "StrictHomogeneity.ZFSource", "Tableau", "TermModel", "TransferTests", "ZFF.Cutoffs", "ZFF.Game", "ZFF.Incidence", "ZFF.Palette", "ZFF.Pigeonhole", "ZFF.Theory", "ZFF.Types"]
  let env ← getEnv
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
