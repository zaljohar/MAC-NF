import ExactMac.MacF

/-!
# Finite pure requirements for the Mac_F route

At a finite stage the seven clauses still hold in full, but the ordinary
pure sentences required of the ambient structure can be restricted to
a finite list. Only one ordinary model of each finite problem is needed.
The carriers may differ from one finite problem to another.
-/

namespace ExactMac
open StrictHomogeneity FirstOrder Language
open BoffaF.FO

def FiniteMacF : Prop :=
  ∀ Δ : Finset (Fml Empty 0), (Δ : Set (Fml Empty 0)) ⊆ MacLane.base →
    ∃ (M : Type) (E : M → M → Prop) (S : M) (F : M → M → Prop),
      Seven E S F ∧ ∀ φ ∈ Δ, φ.eval E Empty.elim Fin.elim0

private theorem finite_preimage (s : Finset (L true).Sentence)
    (hs : (s : (L true).Theory) ⊆ MacF) :
    ∃ Δ : Finset (Fml Empty 0), (Δ : Set (Fml Empty 0)) ⊆ MacLane.base ∧
      ∀ σ ∈ s, σ = sevenAx ∨ ∃ φ ∈ Δ, σ = BoffaF.FO.translate φ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert σ t _ ih =>
    have sub : (t : (L true).Theory) ⊆ MacF :=
      fun τ hτ => hs (Finset.mem_insert_of_mem hτ)
    obtain ⟨Δ,hΔ,cover⟩ := ih sub
    rcases hs (Finset.mem_insert_self σ t) with h | ⟨φ,hφ,e⟩
    · refine ⟨Δ,hΔ,?_⟩
      intro τ ht
      rcases Finset.mem_insert.mp ht with rfl | hτ
      · exact Or.inl h
      · exact cover τ hτ
    · refine ⟨insert φ Δ,?_,?_⟩
      · intro ψ hψ
        rcases Finset.mem_insert.mp hψ with rfl | hψ'
        · exact hφ
        · exact hΔ hψ'
      · intro τ ht
        rcases Finset.mem_insert.mp ht with rfl | hτ
        · exact Or.inr ⟨φ,Finset.mem_insert_self _ _,e⟩
        · rcases cover τ hτ with h | ⟨ψ,hψ,h⟩
          · exact Or.inl h
          · exact Or.inr ⟨ψ,Finset.mem_insert_of_mem hψ,h⟩

theorem finite_macF_iff : FiniteMacF ↔ Ground.Consistent MacF := by
  constructor
  · intro family
    apply Ground.consistent_iff_finite.mpr
    intro s hs
    obtain ⟨Δ,hΔ,cover⟩ := finite_preimage s hs
    obtain ⟨M,E,S,F,hf,hp⟩ := family Δ hΔ
    letI : Nonempty M := ⟨S⟩
    letI : (L true).Structure M := boffaStructure E S F
    haveI : M ⊨ (s : (L true).Theory) := by
      apply (Theory.model_iff _).mpr
      intro σ hσ
      rcases cover σ hσ with rfl | ⟨φ,hφ,rfl⟩
      · exact (seven_eval M).mpr hf
      · exact (sent_translate (M := M) φ).mpr (hp φ hφ)
    exact Ground.soundness (Theory.Model.isSatisfiable M)
  · intro h Δ hΔ
    obtain ⟨M,E,S,F,hb,hf⟩ := macF_iff.mp h
    exact ⟨M,E,S,F,hf,fun φ hφ => (MacLane.eval_base E).mpr hb φ (hΔ hφ)⟩

theorem nf_of_finite_macF (family : FiniteMacF) :
    Ground.Consistent WeakBoffa.NFTheory :=
  nf_of_macF (finite_macF_iff.mp family)

end ExactMac
