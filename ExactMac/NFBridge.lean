import ZFF
import ExactMac.Collapse
import ExactMac.SmallBasis
import BoffaF.FullNF

/-!
# From the external ZF model to the repository's full NF theory

Apply the common point collapse. The small witness hull then puts its
five operations in the universe of the original NF tableau calculus.
-/

namespace ZFF.Models

universe u
variable {M : Type u} {G : Base M} {S : M} {F : M → M → Prop}

theorem collapse (h : Models G S F) : ExactMac.Collapse G.mem S F where
  toSeven := ⟨h.D,h.CD,h.I,h.Surj,h.U,h.UC,h.UIRS⟩
  ext := h.zf.ext
  pair := h.zf.pair
  cut := fun a b => h.zf.sep S
    (fun z => ¬ (G.mem z a ∧ G.mem z b))
    (.neg (.and (.mem .v0 (.param a)) (.mem .v0 (.param b))))

theorem toSmallNF (h : Models G S F) : BoffaF.HasNF :=
  ExactMac.WitnessHull.lower h.collapse.basis h.collapse.rel_ext

end ZFF.Models

namespace ExactMac

/-- A version using only the existence of a model of the seven-clause
extension of ZF in the indicated universe. -/
theorem basis_of_zff.{u} (h : ZFF.HasModel.{u}) : BoffaF.HasNF := by
  obtain ⟨M,G,S,F,H⟩ := h
  exact ZFF.Models.toSmallNF H

/-- The external construction here is in the Lean metatheory. -/
theorem nfBasis : BoffaF.HasNF :=
  basis_of_zff ZFF.model_ZF_F

/-- No refutation of the original stratified comprehension scheme. -/
theorem nfConsistency : Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory :=
  BoffaF.basis_to_consistency nfBasis

end ExactMac
