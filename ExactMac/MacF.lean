import ExactMac.Theory
import ExactMac.Collapse
import BoffaF.Syntax
import BoffaF.FullNF

/-!
# Mac with an external relation

The first-order language is the expanded signature from BoffaF.Syntax.
Its sole constant names S. The clauses are the seven F sentences only.
Neither the Quine-atom condition nor a separate nonemptiness sentence is
used. Every instance of Separation is translated from the pure Mac base.

The two consistency implications here use the input model. No ambient
model existence theorem, including the ZF construction, is imported.
-/

namespace BoffaF.FO

open FirstOrder Language

/-- Keep just D, CD, I, Surj, U, UC and UIRS. -/
def sevenAx : P true 0 :=
  domainAx ⊓ (codomainAx ⊓ (injectAx ⊓ (surjAx ⊓ (unionAx ⊓ (compAx ⊓ meetAx)))))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem seven_eval (M : Type) [(L true).Structure M] :
    M ⊨ sevenAx ↔ ExactMac.Seven (elem true M) (points M) (imageRel M) := by
  rw [sent_eval]
  simp only [sevenAx,domainAx,codomainAx,injectAx,surjAx,unionAx,unionBody,
    compAx,compBody,triple,meetAx,meetBody,overlapBody,sat_all,sat_ex,sat_inf,
    sat_iff,sat_imp,sat_eq,sat_pair,sat_sub,sat_mem,sat_link,val_v,val_s]
  constructor
  · rintro ⟨hd,hcd,hi,hs,hu,hc,hj⟩
    exact ⟨hd,hcd,hi,hs,hu,hc,hj⟩
  · intro h
    exact ⟨h.D,h.CD,h.I,h.Surj,h.U,h.UC,h.UIRS⟩

end BoffaF.FO

namespace ExactMac

open FirstOrder Language StrictHomogeneity
open BoffaF.FO

/-- The expanded theory in the signature with membership, S and F. -/
def MacF : (L true).Theory :=
  {σ | σ = sevenAx ∨ ∃ φ ∈ MacLane.base, σ = BoffaF.FO.translate φ}

def HasMacF : Prop :=
  ∃ (M : Type) (E : M → M → Prop) (S : M) (F : M → M → Prop),
    MacLane.BaseProperties E ∧ Seven E S F

theorem exact_macF (M : Type) [(L true).Structure M] :
    M ⊨ MacF ↔
      MacLane.BaseProperties (BoffaF.FO.elem true M) ∧
      Seven (BoffaF.FO.elem true M) (points M) (imageRel M) := by
  rw [Theory.model_iff]
  constructor
  · intro h
    refine ⟨(MacLane.eval_base _).mp ?_,(seven_eval M).mp (h sevenAx (Or.inl rfl))⟩
    intro φ hφ
    exact (sent_translate (M := M) φ).mp
      (h (BoffaF.FO.translate φ) (Or.inr ⟨φ,hφ,rfl⟩))
  · rintro ⟨hb,hf⟩ σ (rfl | ⟨φ,hφ,rfl⟩)
    · exact (seven_eval M).mpr hf
    · exact (sent_translate (M := M) φ).mpr ((MacLane.eval_base _).mpr hb φ hφ)

theorem macF_sat : MacF.IsSatisfiable ↔ HasMacF := by
  constructor
  · rintro ⟨M⟩
    exact ⟨M,BoffaF.FO.elem true M,points M,imageRel M,
      (exact_macF M).mp (inferInstance : M ⊨ MacF)⟩
  · rintro ⟨M,E,S,F,hb,hf⟩
    letI : Nonempty M := ⟨S⟩
    letI : (L true).Structure M := boffaStructure E S F
    haveI : M ⊨ MacF := (exact_macF M).mpr ⟨hb,hf⟩
    exact Theory.Model.isSatisfiable M

theorem macF_iff : Ground.Consistent MacF ↔ HasMacF := by
  letI : Countable (L true).Symbols := boffa_countable
  exact (Ground.consistent_iff_satisfiable (T := MacF)).trans macF_sat

/-- Forget S and F on the original carrier. -/
theorem mac_of_macF (h : Ground.Consistent MacF) : Ground.Consistent Mac := by
  obtain ⟨M,E,S,F,hb,_⟩ := macF_iff.mp h
  exact mac_iff.mpr ⟨M,E,⟨S⟩,hb⟩

open StrictHomogeneity.BoundedBoffa

/-- A single bounded Separation instance with ordinary set parameters
supplies the Sheffer operation in the collapse. -/
theorem collapse_of_macF {M : Type} {E : M → M → Prop} {S : M} {F : M → M → Prop}
    (hb : MacLane.BaseProperties E) (hf : Seven E S F) : Collapse E S F where
  toSeven := hf
  ext := hb.ext
  pair := hb.pair
  cut := by
    letI : Nonempty M := ⟨S⟩
    intro a b
    have h : BDef E (fun v : Fin 1 → M => ¬ (E (v 0) a ∧ E (v 0) b)) :=
      bdef_not (bdef_and
        (bdef_mem (E := E) (n := 1) (.var 0) (.constant a))
        (bdef_mem (E := E) (n := 1) (.var 0) (.constant b)))
    obtain ⟨φ,hd,hφ⟩ := h
    obtain ⟨c,hc⟩ := paramSeparation hb.separation φ S hd
    exact ⟨c,fun z => (hc z).trans (and_congr_right fun _ => hφ ![z])⟩

/-- On the domain of F take x ∈' y iff x ∈ F(y). -/
theorem basis_of_macF (h : HasMacF) : BoffaF.HasNF := by
  obtain ⟨M,E,S,F,hb,hf⟩ := h
  have C := collapse_of_macF hb hf
  exact ⟨Collapse.Domain E S,C.basis,C.rel_ext⟩

/-- The target includes the original stratified comprehension scheme. -/
theorem nf_of_macF (h : Ground.Consistent MacF) :
    Ground.Consistent WeakBoffa.NFTheory :=
  BoffaF.basis_to_consistency (basis_of_macF (macF_iff.mp h))

end ExactMac
