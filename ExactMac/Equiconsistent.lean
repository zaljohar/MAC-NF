import ExactMac.Internal.Mac
import ExactMac.Typed.Mac

/-!
# Mac, Mac_F and NF are equiconsistent

Each implication is proved from its hypothesis. No model of Mac, NF or ZF
from outside is used. These are theorems of Lean, not PA derivations.
-/

namespace ExactMac
open StrictHomogeneity

theorem mac_equiconsistent_nf :
    Ground.Consistent Mac ↔ Ground.Consistent WeakBoffa.NFTheory :=
  ⟨nf_from_mac, mac_from_nf⟩

theorem all_equiconsistent :
    (Ground.Consistent Mac ↔ Ground.Consistent MacF) ∧
    (Ground.Consistent MacF ↔ Ground.Consistent WeakBoffa.NFTheory) :=
  ⟨macF_equiconsistent_mac.symm, macF_equiconsistent_nf⟩
end ExactMac
