import ExactMac.BoffaToMacF
import ExactMac.Finite
import ExactMac.Transfer
import ExactMac.Uniform.Check
import ExactMac.ShortListNF
import ExactMac.Equiconsistent

/-!
# Relative transfers using the input model

This root uses neither the cumulative model nor ZFF.model_ZF_F.
The Scott hypothesis in the first transfer is stronger than pure Mac.
-/

namespace ExactMac
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged

/-- The interpretation is on the points of S. No assumption on the
cardinality or external well-foundedness of the ambient model is needed. -/
theorem nf_on_points {M : Type} {E : M → M → Prop} {S : M} {F : M → M → Prop}
    (h : MacLane.BaseProperties E) (hf : Seven E S F) :
    NFModel (fun x y : Collapse.Domain E S => ∃ z, F y.val z ∧ E x.val z) := by
  let C := collapse_of_macF h hf
  let N : BoffaF.NF := ⟨Collapse.Domain E S,C.basis,C.rel_ext⟩
  have e : (fun x y : Collapse.Domain E S => ∃ z, F y.val z ∧ E x.val z) =
      C.rel := by
    funext x y
    apply propext
    constructor
    · rintro ⟨z,hz,hxz⟩
      unfold Collapse.rel
      rw [C.value_unique y hz]
      exact hxz
    · exact fun hx => ⟨C.value y,C.value_spec y,hx⟩
  rw [e]
  exact N.full

/-- Start with a specified Scott expansion and retain its membership
relation throughout the construction of F. -/
theorem nf_on_scott_points {M : Type} {E : M → M → Prop}
    (h : MacLane.BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hs : ScottShift h.pair (MacLane.LowerRank E) j) :
    ∃ (S : M) (F : M → M → Prop), Seven E S F ∧
      NFModel (fun x y : Collapse.Domain E S => ∃ z, F y.val z ∧ E x.val z) := by
  obtain ⟨S,F,hf⟩ := seven_of_scott h j hj hs
  exact ⟨S,F,hf,nf_on_points h hf⟩

theorem via_macF (hc : Ground.Consistent MacLane.boffa) :
    Ground.Consistent MacF ∧ Ground.Consistent Mac ∧
      Ground.Consistent WeakBoffa.NFTheory := by
  have hF := macF_of_boffa hc
  exact ⟨hF,mac_of_macF hF,nf_of_macF hF⟩

end ExactMac
