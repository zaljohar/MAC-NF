import ZFF.Realization
import ZFF.Controls

/-!
# A direct model and syntactic consistency for ZF with the external F axioms
-/
namespace ZFF

theorem model_ZF_F : HasModel.{1} :=
  model_of_transfer pure_transfer

theorem con_ZF_F : Con :=
  con_of_model model_ZF_F

theorem no_derivation_of_false : ¬ FOL.Derives [] FOL.Formula.bot :=
  con_ZF_F

/-- The same structure satisfies all the syntactic axioms for arbitrary
assignments and refutes the F-diagonal instance of Separation. -/
theorem model_and_boundary :
    ∃ (M : Type 1) (w : FOL.World M),
      (∀ (φ : FOL.Formula), FOL.Axiom φ → ∀ ρ, φ.trueAt w ρ) ∧
      (∀ ρ, ¬ (FOL.Sentence.sep FOL.antiBody).trueAt w ρ) := by
  obtain ⟨M,B,S,F,h⟩ := model_ZF_F
  let w : FOL.World M := ⟨B,S,F⟩
  exact ⟨M,w,fun _ ax ρ => FOL.Axiom.sound w h ρ ax,
    fun ρ => FOL.no_mixed_separation (w := w) h ρ⟩

theorem diagonal_separation_underivable :
    ¬ FOL.Derives [] (FOL.Sentence.sep FOL.antiBody) := by
  obtain ⟨M,B,S,F,h⟩ := model_ZF_F
  let w : FOL.World M := ⟨B,S,F⟩
  intro d
  exact FOL.no_mixed_separation (w := w) h (fun _ => S)
    (d.sound (w := w) h (fun _ => S) (fun _ hm => False.elim (List.not_mem_nil hm)))

end ZFF
