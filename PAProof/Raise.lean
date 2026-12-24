import PAProof.Complete

/-!
# Partial truth is enough

A theory is consistent if it is true in a definable structure according to a
truth definition for some class F of formulas that contains its axioms. No
truth definition for all formulas is needed. The proof goes up one logical
sign at a time, taking a new model at each step.
-/

namespace PAProof
variable [G : Gnd]
attribute [local irreducible] pr

theorem Imp_ne_All {a b c : N} : Imp a b ≠ All c := fun h => tgn (by decide) h
theorem At_ne_Imp {r : ℕ} (hr : r < 3) {i j a b : N} : At r i j ≠ Imp a b := fun h => tgn (by omega) h
theorem At_ne_All {r : ℕ} (hr : r < 3) {i j a : N} : At r i j ≠ All a := fun h => tgn (by omega) h
theorem Bot_ne_Imp {a b : N} : Bot ≠ Imp a b := fun h => tgn (by decide) h
theorem Bot_ne_All {a : N} : Bot ≠ All a := fun h => tgn (by decide) h

/-- One more logical sign. -/
def Up (F : N → Prop) (a : N) : Prop := F a ∨ (∃ b c, a = Imp b c ∧ F b ∧ F c) ∨ ∃ b, a = All b ∧ F b

theorem raise {F F' : N → Prop} (hF : Cls F) (up : ∀ a, F' a → Up F a)
    {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (h : Truth F k0 E D) :
    ∃ D', Truth F' k0 E D' ∧ ∀ a, F a → ∀ w, D' a w ↔ D a w := by
  have dF := hF.d; have dD := h.d
  let D' : N → N → Prop := fun a w => (F a ∧ D a w) ∨ (¬ F a ∧
    ((∃ b c, a = Imp b c ∧ (D b w → D c w)) ∨ ∃ b, a = All b ∧ ∀ x : K, D b (pr (cd x) w)))
  have old : ∀ a, F a → ∀ w, D' a w ↔ D a w := fun a ha w => by simp [D', ha]
  have at' : ∀ {r i j}, r < 3 → F' (At r i j) → F (At r i j) := fun hr h => by
    rcases up _ h with h | ⟨_, _, e, _⟩ | ⟨_, e, _⟩
    · exact h
    · exact (At_ne_Imp hr e).elim
    · exact (At_ne_All hr e).elim
  refine ⟨D', ⟨by dsimp only [D']; pdf, ?_, ?_, ?_, ?_, ?_⟩, old⟩
  · rintro w (⟨_, k⟩ | ⟨_, ⟨b, c, e, _⟩ | ⟨b, e, _⟩⟩)
    · exact h.bot w k
    · exact Bot_ne_Imp e
    · exact Bot_ne_All e
  · intro i j w f; have f := at' (by decide) f; rw [old _ f, h.eq _ _ _ f]
  · intro i j w f; have f := at' (by decide) f; rw [old _ f, h.mem _ _ _ f]
  · intro a b w f
    by_cases c : F (Imp a b)
    · rw [old _ c, old _ (hF.imp c).1, old _ (hF.imp c).2, h.imp _ _ _ c]
    · rcases up _ f with k | ⟨a', b', e, ha, hb⟩ | ⟨_, e, _⟩
      · exact (c k).elim
      · obtain ⟨rfl, rfl⟩ := Imp_inj e
        rw [old _ ha, old _ hb]
        constructor
        · rintro (⟨k, _⟩ | ⟨_, ⟨a', b', e, k⟩ | ⟨_, e, _⟩⟩)
          · exact (c k).elim
          · obtain ⟨rfl, rfl⟩ := Imp_inj e; exact k
          · exact (Imp_ne_All e).elim
        · exact fun k => .inr ⟨c, .inl ⟨a, b, rfl, k⟩⟩
      · exact (Imp_ne_All e).elim
  · intro a w f
    by_cases c : F (All a)
    · rw [old _ c, h.all _ _ c]; exact forall_congr' fun x => (old _ (hF.all c) _).symm
    · rcases up _ f with k | ⟨_, _, e, _⟩ | ⟨a', e, ha⟩
      · exact (c k).elim
      · exact (Imp_ne_All e.symm).elim
      · obtain rfl := All_inj e
        simp only [old _ ha]
        constructor
        · rintro (⟨k, _⟩ | ⟨_, ⟨_, _, e, k⟩ | ⟨a', e, k⟩⟩)
          · exact (c k).elim
          · exact (Imp_ne_All e.symm).elim
          · obtain rfl := All_inj e; exact k
        · exact fun k => .inr ⟨c, .inr ⟨a, rfl, k⟩⟩

/-- The atoms and ⊥ of U are in F. -/
def Low (U F : N → Prop) : Prop := (∀ a, F a → U a) ∧ (U Bot → F Bot) ∧
  (∀ i j, U (At 1 i j) → F (At 1 i j)) ∧ ∀ i j, U (At 2 i j) → F (At 2 i j)

theorem rank_ex {F : N → Prop} (dF : Dp F) : ∃ rk : N → N, Df rk ∧ (∀ a, F a → rk a = 0) ∧
    (∀ a b, ¬ F (Imp a b) → rk (Imp a b) = max (rk a) (rk b) + 1) ∧ ∀ a, ¬ F (All a) → rk (All a) = rk a + 1 := by
  classical
  have dm : ∀ {X : Type} [Cd X] {f g : X → N}, Df f → Df g → Df fun x => max (f x) (g x) := by
    intro X _ f g hf hg
    exact (Df.ite (P := fun x => f x ≤ g x) (by pdf) hg hf).congr fun p => by simp only [max_def]
  let H : N → N → N → N := fun _ a s => if F a then 0 else
    if a = Imp (hd (tl a)) (tl (tl a)) then max (get s (hd (tl a))) (get s (tl (tl a))) + 1
    else if a = All (tl a) then get s (tl a) + 1 else 0
  have dH : Df fun p : N × N × N => H p.1 p.2.1 p.2.2 := by
    dsimp only [H]
    exact .ite (by pdf) (.const _) (.ite (by pdf) (.add (dm (by pdf) (by pdf)) (.const _)) (by pdf))
  obtain ⟨R, dR, h⟩ := wrec_ex (X := N) (H := H) dH
  refine ⟨R 0, Df.sep dR 0, fun a ha => ?_, fun a b n => ?_, fun a n => ?_⟩
  · obtain ⟨s, _, e⟩ := h 0 a; rw [e]; simp [H, ha]
  · obtain ⟨s, h1, e⟩ := h 0 (Imp a b)
    have t : tl (Imp a b) = pr a b := by unfold Imp tg; rw [tl_pr]
    rw [e, ← h1 a (lt_Imp1 a b), ← h1 b (lt_Imp2 a b)]
    simp only [H, n, if_false, t, hd_pr, tl_pr, if_true]
  · obtain ⟨s, h1, e⟩ := h 0 (All a)
    have t : tl (All a) = a := by unfold All tg; rw [tl_pr]
    rw [e, ← h1 a (lt_All a)]
    simp only [H, n, if_false, t, if_true]
    rw [if_neg fun h => Imp_ne_All h.symm]

theorem consistent {U F T : N → Prop} (hU : Cls U) (hF : Cls F) (low : Low U F) (dT : Dp T)
    {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (h : Truth F k0 E D)
    (hT : ∀ a, T a → F a ∧ ∀ w, D a w) : Con U T := by
  obtain ⟨rk, drk, r0, r1, r2⟩ := rank_ex hF.d
  have dU := hU.d
  let M : N → N → Prop := fun n a => U a ∧ rk a ≤ n
  have dM : Dp fun p : N × N => M p.1 p.2 := by dsimp only [M]; pdf
  have sub : ∀ n a, F a → M n a := fun n a ha => ⟨low.1 a ha, by rw [r0 a ha]; exact zero_le' n⟩
  have cM : ∀ n, Cls (M n) := by
    intro n
    refine ⟨dM.slice n, sub n _ hF.at1, sub n _ hF.at2, ?_⟩
    rintro a ⟨ha, hr⟩
    rcases hU.cs a ha with e | e | e | ⟨b, c, rfl, k1, k2⟩ | ⟨b, rfl, k⟩
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr (.inl e))
    · refine .inr (.inr (.inr (.inl ⟨b, c, rfl, ?_⟩)))
      by_cases f : F (Imp b c)
      · exact ⟨sub n _ (hF.imp f).1, sub n _ (hF.imp f).2⟩
      · rw [r1 _ _ f] at hr
        have := le_trans (le_add_of_nonneg_right (zero_le' 1)) hr
        exact ⟨⟨k1, (le_max_left _ _).trans this⟩, ⟨k2, (le_max_right _ _).trans this⟩⟩
    · refine .inr (.inr (.inr (.inr ⟨b, rfl, k, ?_⟩)))
      by_cases f : F (All b)
      · exact (sub n _ (hF.all f)).2
      · rw [r2 _ f] at hr
        exact le_trans (le_add_of_nonneg_right (zero_le' 1)) hr
  have M0 : ∀ a, M 0 a → F a := by
    rintro a ⟨ha, hr⟩
    by_contra n
    rcases hU.cs a ha with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨b, c, rfl, k1, k2⟩ | ⟨b, rfl, k⟩
    · exact n (low.2.1 ha)
    · exact n (low.2.2.1 _ _ ha)
    · exact n (low.2.2.2 _ _ ha)
    · rw [r1 _ _ n] at hr; exact absurd hr (not_le.mpr (lt_succ.mpr (zero_le' _)))
    · rw [r2 _ n] at hr; exact absurd hr (not_le.mpr (lt_succ.mpr (zero_le' _)))
  have MS : ∀ n a, M (n+1) a → Up (M n) a := by
    rintro n a ⟨ha, hr⟩
    by_cases f : F a
    · exact .inl (sub n a f)
    rcases hU.cs a ha with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨b, c, rfl, k1, k2⟩ | ⟨b, rfl, k⟩
    · exact (f (low.2.1 ha)).elim
    · exact (f (low.2.2.1 _ _ ha)).elim
    · exact (f (low.2.2.2 _ _ ha)).elim
    · rw [r1 _ _ f] at hr
      have := le_of_add_le_add_right hr
      exact .inr (.inl ⟨b, c, rfl, ⟨k1, (le_max_left _ _).trans this⟩, ⟨k2, (le_max_right _ _).trans this⟩⟩)
    · rw [r2 _ f] at hr
      exact .inr (.inr ⟨b, rfl, k, le_of_add_le_add_right hr⟩)
  have dRef : Dp fun p : N × N => Ref (M p.1) T p.2 := by
    have := Dp.der' (Y := N) (B := fun n => Bs (M n) T) core_ok (by unfold Bs; pdf)
    exact this.comp (f := fun p : N × N => (p.1, tg 2 p.2)) (by pdf)
  have all : ∀ n, Con (M n) T := by
    refine ind (P := fun n => Con (M n) T) (dRef.comp (f := fun n : N => (n, (0 : N))) (by pdf)).not ?_ ?_
    · have hh : M 0 = F := funext fun a => propext ⟨M0 a, sub 0 a⟩
      rw [hh]; exact sound hF h dT hT
    · intro n c
      obtain ⟨K, _, k0, E, D, t, ht⟩ := complete (cM n) dT (fun a ha => sub n a (hT a ha).1) c
      obtain ⟨D', t', ag⟩ := raise (cM n) (MS n) t
      exact sound (cM (n+1)) t' dT fun a ha =>
        ⟨sub _ a (hT a ha).1, fun w => (ag a (sub n a (hT a ha).1) w).mpr (ht a ha w)⟩
  intro r
  suffices h : ∀ g, Ref U T g → ∃ n, ∀ m, n ≤ m → Ref (M m) T g by
    obtain ⟨n, h⟩ := h 0 r; exact all n (h n le_rfl)
  intro g r
  have dMm := fun m => dM.slice m
  refine Ref.ind (P := fun g => ∃ n, ∀ m, n ≤ m → Ref (M m) T g) dU dT
    (Dp.ex (P := fun g n => _) (Dp.all (P := fun (p : N × N) m => p.2 ≤ m → Ref (M m) T p.1) (.imp (by pdf)
      (dRef.comp (f := fun p : (N × N) × N => (p.2, p.1.1)) (by pdf)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · exact fun g e m => ⟨0, fun k _ => Ref.bot (dMm k) dT m⟩
  · exact fun g a e m m' => ⟨0, fun k _ => Ref.close (dMm k) dT m m'⟩
  · rintro g a e ha ⟨n1, h1⟩ ⟨n2, h2⟩
    exact ⟨max (rk a) (max n1 n2), fun k hk => Ref.cut ⟨ha, (le_max_left _ _).trans hk⟩
      (h1 k (((le_max_left _ _).trans (le_max_right _ _)).trans hk))
      (h2 k (((le_max_right _ _).trans (le_max_right _ _)).trans hk))⟩
  · rintro g a b e m ⟨n1, h1⟩ ⟨n2, h2⟩
    exact ⟨max n1 n2, fun k hk => Ref.impY (dMm k) dT m (h1 k ((le_max_left _ _).trans hk))
      (h2 k ((le_max_right _ _).trans hk))⟩
  · rintro g a b e m ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.impN (dMm k) dT m (h1 k hk)⟩
  · rintro g a e c m ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.allY (dMm k) dT m (h1 k hk)⟩
  · rintro g a e c m hc ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.allN (dMm k) dT m hc (h1 k hk)⟩
  · rintro g i j e _ (rfl | rfl) l1 l2 m ⟨n1, h1⟩
    · exact ⟨n1, fun k hk => Ref.eqY (dMm k) dT l1 l2 m (h1 k hk)⟩
    · exact ⟨n1, fun k hk => Ref.memY (dMm k) dT l1 l2 m (h1 k hk)⟩
  · rintro g i j e _ (rfl | rfl) l1 l2 m ⟨n1, h1⟩
    · exact ⟨n1, fun k hk => Ref.eqN (dMm k) dT l1 l2 m (h1 k hk)⟩
    · exact ⟨n1, fun k hk => Ref.memN (dMm k) dT l1 l2 m (h1 k hk)⟩
  · rintro g c ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.refl (h1 k hk)⟩
  · rintro g c d d' m m' ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.eqE (dMm k) dT m m' (h1 k hk)⟩
  · rintro g c d c' d' m m' m2 ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.eqM (dMm k) dT m m' m2 (h1 k hk)⟩
  · rintro g a e ha ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.ax ha (h1 k hk)⟩
end PAProof
