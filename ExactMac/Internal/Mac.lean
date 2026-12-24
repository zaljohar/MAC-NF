import ExactMac.Internal.Comparison
import ExactMac.Transfer

/-!
# From a model of Mac to a model of NF, and to a model of Mac_F
-/

namespace ExactMac
open StrictHomogeneity
/-- The construction inside an arbitrary model of Mac. -/
theorem nf_of_mac_model {M : Type} {E : M → M → Prop} (h : MacLane.BaseProperties E) :
    BoffaF.HasNF := by
  letI : Internal.Gnd := ⟨M, E, h⟩
  exact GraphLimit.nf_of_comparisons Internal.comparisons

theorem nf_from_mac (h : Ground.Consistent Mac) : Ground.Consistent WeakBoffa.NFTheory := by
  obtain ⟨M, E, _, hb⟩ := mac_iff.mp h
  exact BoffaF.original_iff.mpr (nf_of_mac_model hb)

theorem macF_from_mac (h : Ground.Consistent Mac) : Ground.Consistent MacF :=
  macF_of_mac_of_nf h (nf_from_mac h)

/-- Proved from the given consistency assumption, with no outside model. -/
theorem macF_equiconsistent_mac : Ground.Consistent MacF ↔ Ground.Consistent Mac :=
  ⟨mac_of_macF, macF_from_mac⟩
end ExactMac
