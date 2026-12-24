import ExactMac.GraphPositions
import ExactMac.GraphRead

/-! The graph comparison criterion. No model of set theory is used here. -/

namespace ExactMac.GraphLimit
open FirstOrder Language ZFF.EF

theorem limit (h : ∀ n, ∃ A : Sorted, color n A.points = color n A.sets) :
    ∃ (U : Type) (_ : Countable U) (H : Rels U), H.Core ∧ ∀ k, H.Step k := by
  let W : LG.Theory := {coreAx} ∪ Set.range stepAx
  have con : Ground.Consistent W := by
    apply Ground.consistent_iff_finite.mpr
    intro t ht
    obtain ⟨N, hN⟩ : ∃ N, ∀ σ ∈ t, σ = coreAx ∨ ∃ n < N, σ = stepAx n := by
      classical
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert τ t _ ih =>
        obtain ⟨N, hN⟩ := ih fun σ hσ => ht (Finset.mem_insert_of_mem hσ)
        rcases ht (Finset.mem_insert_self τ t) with k | ⟨n, rfl⟩
        · refine ⟨N, fun σ hσ => ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσ
          · exact Or.inl k
          · exact hN σ hσ
        · refine ⟨max N (n+1), fun σ hσ => ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσ
          · exact Or.inr ⟨n, by omega, rfl⟩
          · rcases hN σ hσ with k | ⟨i, hi, k⟩
            · exact Or.inl k
            · exact Or.inr ⟨i, by omega, k⟩
    obtain ⟨A, hA⟩ := h N
    have hc := item_core (A := A) (D := 4*N) hA
    obtain ⟨p, _⟩ := hc.start
    letI : Nonempty (Item A) := ⟨p⟩
    letI : LG.Structure (Item A) := (itemRels A (4*N)).str
    haveI : Item A ⊨ (t : LG.Theory) := by
      refine (Theory.model_iff _).mpr fun σ hσ => ?_
      rcases hN σ hσ with rfl | ⟨n, hn, rfl⟩
      · exact core_eval.mpr hc
      · exact (step_eval n).mpr (item_step A (4*N) n (by omega))
    exact Ground.soundness (Theory.Model.isSatisfiable (Item A))
  letI := symbols_countable
  obtain ⟨D, cD⟩ := Ground.countable_model con
  have mem : ∀ {σ}, σ ∈ W → D ⊨ σ := fun hσ => Theory.realize_sentence_of_mem W hσ
  exact ⟨D, cD, rels D, core_eval.mp (mem (Or.inl rfl)),
    fun k => (step_eval k).mp (mem (Or.inr ⟨k, rfl⟩))⟩

/-- Finite comparisons at every depth give a bijection with the seven clauses. -/
theorem solution_of_comparisons (h : ∀ n, ∃ A : Sorted, color n A.points = color n A.sets) :
    ∃ X : Type, Nonempty (Solution X) := by
  obtain ⟨U, _, H, hc, hs⟩ := limit h
  obtain ⟨m, so, eqv, te, fo, ba⟩ := play hc hs
  exact solution_of_map hc so eqv te fo ba

/-- The corollary for NF. -/
theorem nf_of_comparisons (h : ∀ n, ∃ A : Sorted, color n A.points = color n A.sets) :
    BoffaF.HasNF := by
  obtain ⟨X, ⟨S⟩⟩ := solution_of_comparisons h
  obtain ⟨N, _, e⟩ := S.six
  exact ⟨X, N, e⟩

end ExactMac.GraphLimit
