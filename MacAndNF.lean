import MacToNF
import NFToMac

/-!
# Mac and NF are equiconsistent

The two directions, each proved from its own hypothesis alone.
-/

namespace MacAndNF
open StrictHomogeneity ExactMac

theorem equiconsistent :
    Ground.Consistent Mac ↔ Ground.Consistent WeakBoffa.NFTheory :=
  ⟨MacToNF.consistency, NFToMac.consistency⟩

end MacAndNF

#print axioms MacAndNF.equiconsistent
