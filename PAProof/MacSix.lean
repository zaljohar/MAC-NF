import PAProof.MacWorld
import PAProof.Stage
import PAProof.Gamma

/-! # From Mac to the six axioms, in every model of PA -/

namespace PAProof.Mc
open ExactMac PAProof ExactMac.Internal.Game ExactMac.GraphLimit Internal.Uniform
open ExactMac.Internal (Int Pow LE LT)
open StrictHomogeneity.DefinableMaps (pair pair_mem)
attribute [local irreducible] PAProof.pr
variable [G : PAProof.Gnd] [W : Internal.Gnd] [cM : Cd W.M] [dE : DE]

/-! ## Towers of every height -/
/-- F is a tower of height m, in terms of F alone. -/
def TF (m : Nn) (F : M) : Prop :=
  (∀ (i : Nn) x, E (Internal.ord (Int.el i) x) F → LE i m) ∧
  (∀ i : Nn, LE i m → ∃ x, E (Internal.ord (Int.el i) x) F) ∧
  (∀ (i : Nn) x y, E (Internal.ord (Int.el i) x) F → E (Internal.ord (Int.el i) y) F → x = y) ∧
  (∀ x, E (Internal.ord (Int.el (Internal.zero : Nn)) x) F → ∀ z, E z x ↔ ∀ y, E y z → E y (Int.set Nn)) ∧
  ∀ (i : Nn) x y, E (Internal.ord (Int.el i) x) F → E (Internal.ord (Int.el (Internal.S i)) y) F →
    ∀ z, E z y ↔ ∀ y, E y z → ∀ u, E u y → E u x
theorem tf_ex (n : N) : ∃ F, TF (nu n) F := by
  refine ind (P := fun n => ∃ F, TF (nu n) F) (by unfold TF; pdf) ?_ ?_ n
  · rw [nu_z]
    obtain ⟨w, hw⟩ := W.h.power (Int.set Nn)
    obtain ⟨e, he⟩ := W.h.empty
    obtain ⟨F, hF⟩ := Internal.Uniform.add e (Internal.ord (Int.el (Internal.zero : Nn)) w)
    have key : ∀ (i : Nn) x, E (Internal.ord (Int.el i) x) F ↔ i = Internal.zero ∧ x = w := fun i x => by
      refine (hF _).trans ⟨?_, fun ⟨h, k⟩ => .inr (by rw [h, k])⟩
      rintro (h | h)
      · exact (he _ h).elim
      · obtain ⟨h1, h2⟩ := Internal.ord_inj h; exact ⟨Int.inj h1, h2⟩
    refine ⟨F, fun i x h => ((key i x).mp h).1 ▸ .refl _, fun i hi => ⟨w, (key i w).mpr ⟨?_, rfl⟩⟩, fun i x y h k => ((key i x).mp h).2.trans ((key i y).mp k).2.symm,
      fun x h => ((key _ x).mp h).2 ▸ hw, fun i x y _ k => ((Internal.S_ne i) ((key _ y).mp k).1).elim⟩
    all_goals
      rcases hi.cases with h | ⟨c, h, _⟩
      · exact h.symm
      · exact absurd h.symm (Internal.S_ne c)
  · rintro n ⟨F, h1, h2, h3, h4, h5⟩
    rw [nu_S]
    obtain ⟨t, ht⟩ := h2 (nu n) (.refl _)
    obtain ⟨w, hw⟩ := Internal.Uniform.power2 t
    obtain ⟨F', hF⟩ := Internal.Uniform.add F (Internal.ord (Int.el (Internal.S (nu n))) w)
    have key : ∀ (i : Nn) x, E (Internal.ord (Int.el i) x) F' ↔ E (Internal.ord (Int.el i) x) F ∨ i = Internal.S (nu n) ∧ x = w := fun i x => by
      refine (hF _).trans (or_congr_right ⟨fun h => ?_, fun ⟨h, k⟩ => by rw [h, k]⟩)
      obtain ⟨h1, h2⟩ := Internal.ord_inj h; exact ⟨Int.inj h1, h2⟩
    have no : ∀ x, ¬ E (Internal.ord (Int.el (Internal.S (nu n))) x) F := fun x h => LT.irrefl _ (h1 _ _ h)
    refine ⟨F', fun i x h => ?_, fun i hi => ?_, fun i x y h k => ?_, fun x h => ?_, fun i x y h k => ?_⟩
    · rcases (key i x).mp h with h | ⟨rfl, _⟩
      · exact (h1 _ _ h).succ
      · exact .refl _
    · rcases hi.cases with e | ⟨c, e, l⟩
      · exact ⟨w, (key _ _).mpr (.inr ⟨e.symm, rfl⟩)⟩
      · obtain rfl := Internal.S_inj e
        exact (h2 i l).imp fun x h => (key _ _).mpr (.inl h)
    · rcases (key i x).mp h with h | ⟨e0, e0'⟩ <;> rcases (key i y).mp k with k | ⟨e, e'⟩
      · exact h3 _ _ _ h k
      · subst e; exact (no _ h).elim
      · subst e0; exact (no _ k).elim
      · exact e0'.trans e'.symm
    · rcases (key _ x).mp h with h | ⟨e, _⟩
      · exact h4 x h
      · exact (Internal.S_ne _ e.symm).elim
    · rcases (key i x).mp h with h | ⟨rfl, rfl⟩
      · rcases (key _ y).mp k with k | ⟨e, rfl⟩
        · exact h5 _ _ _ h k
        · obtain rfl := Internal.S_inj e
          obtain rfl := h3 _ _ _ h ht
          exact hw
      · rcases (key _ y).mp k with k | ⟨e, _⟩
        · exact (LT.irrefl _ ((h1 _ _ k).succ)).elim
        · exact (LT.irrefl (nu n) (by show LE (Internal.S (nu n)) (nu n); rw [Internal.S_inj e]; exact .refl _)).elim
theorem tower (n : N) : ∃ F t, IsTower (nu n) F t := by
  classical
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := tf_ex (n+1)
  rw [nu_S] at h1 h2
  have t : ∀ i : Nn, ∃ x, LE i (Internal.S (nu n)) → E (Internal.ord (Int.el i) x) F := fun i => by
    by_cases h : LE i (Internal.S (nu n))
    · exact (h2 i h).imp fun _ h _ => h
    · exact ⟨F, fun k => (h k).elim⟩
  choose t ht using t
  exact ⟨F, t, fun i hi x => ⟨fun h => h3 _ _ _ h (ht i hi), fun e => e ▸ ht i hi⟩,
    h4 _ (ht _ (ExactMac.Internal.zero_le _)), fun i hi => h5 _ _ _ (ht i hi.succ) (ht _ (by exact hi.S'))⟩
end PAProof.Mc
