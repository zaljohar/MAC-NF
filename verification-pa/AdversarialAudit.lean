import PAProof
set_option linter.concreteInstances false
/-! Lock 5. Attempts to cheat, which must fail. -/
open FirstOrder Language PAProof
open BoffaF.Obstruction BoffaF.Obstruction.PA
open StrictHomogeneity (extensionalitySentence)

-- 1. A proof of True cannot stand in for the theorem.
example : Provable (conMac.iff conNF) := by
  fail_if_success exact True.intro
  exact pa_proves
-- 2. One direction cannot stand in for both.
example : Provable (conMac.iff conNF) := by
  fail_if_success exact pa_proves_mac_nf
  fail_if_success exact pa_proves_nf_mac
  exact pa_proves
-- 3. The older theorem of Lean, without PA, cannot stand in for it.
example : Provable (conMac.iff conNF) := by
  fail_if_success exact MacAndNF.equiconsistent
  exact pa_proves
-- 4. Truth in the ordinary numbers cannot stand in for provability.
example (_h : ℕ ⊨ conMac.iff conNF) : Provable (conMac.iff conNF) := by
  fail_if_success exact _h
  exact pa_proves
-- 5. PA, as written here, is consistent, so "provable" is not empty talk.
theorem pa_consistent : Ground.Consistent theory :=
  haveI := model_std; Ground.soundness (Theory.Model.isSatisfiable ℕ)
-- 6. A false sentence is not provable.
theorem not_all : ¬ Provable (⊥ : lang.Sentence) := fun h => standard_sound _ h
-- 7. The negation of the theorem is not provable.
theorem not_neg : ¬ Provable (conMac.iff conNF).not := fun h =>
  (Sentence.realize_not _).mp (standard_sound _ h) (standard_sound _ pa_proves)
-- 8. The two lists of rules are different.
example : macR ≠ nfR := by decide

section
variable [G : Gnd]
/-- 9. Russell's formula "not x ∈ x" has no stratification, even with nonstandard types. -/
theorem no_russell (t : N) : ¬ St (Imp (At 2 0 0) Bot) t := by
  have a2 : ∀ {i j i' j' : N}, At 2 i j = At 2 i' j' → i = i' ∧ j = j' := fun h => pr_inj (tg_inj.mp h).2
  have m : ∀ {a t : N}, St a t → a ≠ At 2 0 0 := fun h => St.ind (P := fun a _ => a ≠ At 2 0 0) (by pdf)
    (fun _ => tgn (by decide)) (fun _ _ _ _ _ _ => tgn (by decide))
    (fun i j t s h1 h2 e => by
      obtain ⟨rfl, rfl⟩ := a2 e
      rw [h1] at h2; exact (lt_add_one (s+1)).ne h2)
    (fun _ _ _ _ _ => tgn (by decide)) (fun _ _ _ _ => tgn (by decide)) h
  intro h
  have := St.ind (P := fun a t => a ≠ At 2 0 0 ∧ a ≠ Imp (At 2 0 0) Bot) (by pdf)
    (fun _ => ⟨tgn (by decide), tgn (by decide)⟩) (fun _ _ _ _ _ _ => ⟨tgn (by decide), tgn (by decide)⟩)
    (fun i j t s h1 h2 => ⟨fun e => by
      obtain ⟨rfl, rfl⟩ := a2 e
      rw [h1] at h2; exact (lt_add_one (s+1)).ne h2, tgn (by decide)⟩)
    (fun a b t h1 _ => ⟨tgn (by decide), fun e => h1.1 (Imp_inj e).1⟩)
    (fun _ _ _ _ => ⟨tgn (by decide), tgn (by decide)⟩) h
  exact this.2 rfl
/-- 10. A formula beginning with an unrestricted "for all" is not bounded. -/
theorem no_unbounded (t : N) : ¬ Dl (All Bot) t := fun h =>
  Dl.ind (P := fun a _ => a ≠ All Bot) (by pdf) (fun _ => tgn (by decide)) (fun _ _ _ _ _ => tgn (by decide))
    (fun _ _ _ _ _ => tgn (by decide)) (fun _ _ _ _ _ => tgn (by decide))
    (fun _ _ _ _ _ e => Bot_ne_Imp (All_inj e).symm) h rfl
/-- 11. The consistency predicate can fail: a theory with the axiom "false" is refuted. -/
theorem falsum_refuted : ¬ Con Fml0 (fun a : N => a = PAProof.Bot) := by
  intro h
  obtain ⟨K, _, k0, E, D, t, ht⟩ := complete cFo (by pdf) (fun a e => by rw [e]; exact fo_bot) h
  exact t.bot 0 (ht _ rfl 0)
/-- 12. "Not x ∈ x" gives no axiom of NF. -/
theorem russell_no_axiom : ¬ AxNF (Cmp (Imp (At 2 0 0) Bot) : N) := by
  intro h
  rcases axNF_iff.mp h with e | ⟨b, s, t, e, st⟩
  · exact tgn (by decide) e
  · have e1 := All_inj (Imp_inj (All_inj (Imp_inj e).1)).1
    have e2 := (Imp_inj (Imp_inj (Imp_inj e1).1).1).2
    exact no_russell _ (by rw [e2]; exact st)
end
#print axioms pa_consistent
#print axioms not_neg
#print axioms no_russell
#print axioms no_unbounded
#print axioms falsum_refuted
#print axioms russell_no_axiom
