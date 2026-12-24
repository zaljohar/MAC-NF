import ExactMac.Typed.Rank
import ExactMac.Transfer

/-!
# Corollaries of the construction inside NF
-/

namespace ExactMac
open StrictHomogeneity

/-- The construction starts with an arbitrary model of NF. -/
theorem mac_of_nf_model (h : BoffaF.HasNF) : ∃ (M : Type) (E : M → M → Prop),
    Nonempty M ∧ MacLane.BaseProperties E := by
  obtain ⟨A, N, he⟩ := h
  letI : Typed.Gnd := ⟨⟨A, N, he⟩⟩
  exact ⟨Typed.L, Typed.Me, ⟨Typed.j 0 Typed.zero⟩, Typed.properties⟩

theorem mac_from_nf (h : Ground.Consistent WeakBoffa.NFTheory) : Ground.Consistent Mac :=
  mac_iff.mpr (mac_of_nf_model (BoffaF.original_iff.mp h))

theorem macF_from_nf (h : Ground.Consistent WeakBoffa.NFTheory) : Ground.Consistent MacF :=
  macF_of_mac_of_nf (mac_from_nf h) h

theorem macF_equiconsistent_nf :
    Ground.Consistent MacF ↔ Ground.Consistent WeakBoffa.NFTheory :=
  ⟨nf_of_macF, macF_from_nf⟩
end ExactMac
