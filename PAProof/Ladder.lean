import PAProof.Bounded

/-!
# From ladders of every height to an endless ladder

The rungs are the elements that belong to themselves. A sentence with models in
which the ladder has height at least r, for every r in N, has one definable
model in which the top rung lies above more than s rungs for every s in N.
-/

namespace PAProof
open StrictHomogeneity
variable [G : Gnd]
attribute [local irreducible] pr

theorem compact {F : N → Prop} (hF : Cls F) {Q : N → N → Prop} (dQ : Dp fun p : N × N => Q p.1 p.2)
    (mono : ∀ i j a, i ≤ j → Q i a → Q j a) (con : ∀ i, Con F (Q i)) : Con F fun a => ∃ i, Q i a := by
  have dF := hF.d
  have dT : Dp fun a => ∃ i, Q i a := by pdf
  have dQm := fun m => dQ.slice m
  have dRef : Dp fun p : N × N => Ref F (Q p.1) p.2 := by
    have := Dp.der' (Y := N) (B := fun n => Bs F (Q n)) core_ok (by unfold Bs; pdf)
    exact this.comp (f := fun p : N × N => (p.1, tg 2 p.2)) (by pdf)
  intro r
  suffices h : ∀ g, Ref F (fun a => ∃ i, Q i a) g → ∃ n, ∀ m, n ≤ m → Ref F (Q m) g by
    obtain ⟨n, h⟩ := h 0 r; exact con n (h n le_rfl)
  intro g r
  refine Ref.ind (P := fun g => ∃ n, ∀ m, n ≤ m → Ref F (Q m) g) dF dT
    (Dp.ex (P := fun g n => _) (Dp.all (P := fun (p : N × N) m => p.2 ≤ m → Ref F (Q m) p.1) (.imp (by pdf)
      (dRef.comp (f := fun p : (N × N) × N => (p.2, p.1.1)) (by pdf)))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · exact fun g e m => ⟨0, fun k _ => Ref.bot dF (dQm k) m⟩
  · exact fun g a e m m' => ⟨0, fun k _ => Ref.close dF (dQm k) m m'⟩
  · rintro g a e ha ⟨n1, h1⟩ ⟨n2, h2⟩
    exact ⟨max n1 n2, fun k hk => Ref.cut ha (h1 k ((le_max_left _ _).trans hk)) (h2 k ((le_max_right _ _).trans hk))⟩
  · rintro g a b e m ⟨n1, h1⟩ ⟨n2, h2⟩
    exact ⟨max n1 n2, fun k hk => Ref.impY dF (dQm k) m (h1 k ((le_max_left _ _).trans hk))
      (h2 k ((le_max_right _ _).trans hk))⟩
  · rintro g a b e m ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.impN dF (dQm k) m (h1 k hk)⟩
  · rintro g a e c m ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.allY dF (dQm k) m (h1 k hk)⟩
  · rintro g a e c m hc ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.allN dF (dQm k) m hc (h1 k hk)⟩
  · rintro g i j e _ (rfl | rfl) l1 l2 m ⟨n1, h1⟩
    · exact ⟨n1, fun k hk => Ref.eqY dF (dQm k) l1 l2 m (h1 k hk)⟩
    · exact ⟨n1, fun k hk => Ref.memY dF (dQm k) l1 l2 m (h1 k hk)⟩
  · rintro g i j e _ (rfl | rfl) l1 l2 m ⟨n1, h1⟩
    · exact ⟨n1, fun k hk => Ref.eqN dF (dQm k) l1 l2 m (h1 k hk)⟩
    · exact ⟨n1, fun k hk => Ref.memN dF (dQm k) l1 l2 m (h1 k hk)⟩
  · rintro g c ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.refl (h1 k hk)⟩
  · rintro g c d d' m m' ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.eqE dF (dQm k) m m' (h1 k hk)⟩
  · rintro g c d c' d' m m' m2 ⟨n1, h1⟩; exact ⟨n1, fun k hk => Ref.eqM dF (dQm k) m m' m2 (h1 k hk)⟩
  · rintro g a e ⟨i, hi⟩ ⟨n1, h1⟩
    exact ⟨max i n1, fun k hk => Ref.ax (mono i k a ((le_max_left _ _).trans hk) hi) (h1 k ((le_max_right _ _).trans hk))⟩

/-! ## The formulas "fewer than s rungs below x" -/
def r1 (b : N) : N := Imp (Neg (At 1 0 (nm 1))) b
def r2 (b : N) : N := Imp (At 2 0 0) (r1 b)
def r3 (b : N) : N := Imp (At 2 0 (nm 1)) (r2 b)
theorem fw_ex : ∃ f : N → N → N, (Df fun p : N × N => f p.1 p.2) ∧ (∀ x, f x 0 = Bot) ∧ ∀ x n, f x (n+1) = All (r3 (f x n)) :=
  rec_ex (X := N) (A := N) (a0 := fun _ => Bot) (h := fun _ _ y => All (r3 y)) (.const _) (by unfold r3 r2 r1 Neg; pdf)
noncomputable def fw : N → N := Classical.choose fw_ex 0
theorem Df.fw' : Df fw := (Classical.choose_spec fw_ex).1.sep 0
theorem fw_z : fw 0 = Bot := (Classical.choose_spec fw_ex).2.1 0
theorem fw_S (n : N) : fw (n+1) = All (r3 (fw n)) := (Classical.choose_spec fw_ex).2.2 0 n

/-- H s x: there are fewer than s rungs below x. -/
structure Ht {K : Type} [Cd K] (E : K → K → Prop) (H : N → K → Prop) : Prop where
  d : Dp fun p : N × K => H p.1 p.2
  z : ∀ x, ¬ H 0 x
  s : ∀ n x, H (n+1) x ↔ ∀ y, E y x → E y y → y ≠ x → H n y
/-- x is the top rung. -/
def Top {K : Type} (E : K → K → Prop) (x : K) : Prop := E x x ∧ ∀ y, E y y → E x y → x = y

/-- The base class: atoms, x ≠ y, and the formulas fw s with their parts. -/
def Fb (a : N) : Prop := a = Bot ∨ (∃ i j, a = At 1 i j) ∨ (∃ i j, a = At 2 i j) ∨ a = Neg (At 1 0 (nm 1)) ∨
  ∃ n, a = r1 (fw n) ∨ a = r2 (fw n) ∨ a = r3 (fw n) ∨ a = fw (n+1)
theorem fb_fw (n : N) : Fb (fw n) := by
  rcases cases n with rfl | ⟨n, rfl⟩
  · exact .inl fw_z
  · exact .inr (.inr (.inr (.inr ⟨n, .inr (.inr (.inr rfl))⟩)))
theorem cFb : Cls Fb := by
  have := Df.fw' (G := G)
  refine ⟨by unfold Fb r3 r2 r1 Neg; pdf, .inr (.inl ⟨_, _, rfl⟩), .inr (.inr (.inl ⟨_, _, rfl⟩)), fun a h => ?_⟩
  have b0 : Fb Bot := .inl rfl
  have b1 : ∀ i j, Fb (At 1 i j) := fun i j => .inr (.inl ⟨i, j, rfl⟩)
  have b2 : ∀ i j, Fb (At 2 i j) := fun i j => .inr (.inr (.inl ⟨i, j, rfl⟩))
  rcases h with h | h | h | rfl | ⟨n, rfl | rfl | rfl | rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl, b1 _ _, b0⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl, .inr (.inr (.inr (.inl rfl))), fb_fw n⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl, b2 _ _, .inr (.inr (.inr (.inr ⟨n, .inl rfl⟩)))⟩)))
  · exact .inr (.inr (.inr (.inl ⟨_, _, rfl, b2 _ _, .inr (.inr (.inr (.inr ⟨n, .inr (.inl rfl)⟩)))⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, fw_S n, .inr (.inr (.inr (.inr ⟨n, .inr (.inr (.inl rfl))⟩)))⟩)))
theorem fb_fo {a : N} (h : Fb a) : Fml0 a := by
  have dw := Df.fw' (G := G); have dF := dFo
  have n1 : Fml0 (Neg (At 1 0 (nm 1))) := fo_imp (fo_eq _ _) fo_bot
  have key : ∀ n, Fml0 (fw n) := ind (P := fun n => Fml0 (fw n)) (by pdf) (by rw [fw_z]; exact fo_bot)
    fun n ih => by rw [fw_S]; exact fo_all (fo_imp (fo_at _ _) (fo_imp (fo_at _ _) (fo_imp n1 ih)))
  rcases h with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | rfl | ⟨n, rfl | rfl | rfl | rfl⟩
  exacts [fo_bot, fo_eq _ _, fo_at _ _, n1, fo_imp n1 (key n), fo_imp (fo_at _ _) (fo_imp n1 (key n)),
    fo_imp (fo_at _ _) (fo_imp (fo_at _ _) (fo_imp n1 (key n))), key _]

section
variable {K : Type} [Cd K] (k0 : K) {E : K → K → Prop} (dE : Dp fun p : K × K => E p.1 p.2) {H : N → K → Prop} (h : Ht E H)
include k0 dE h
/-- Truth for the base class. -/
theorem truthFb : ∃ D, Truth Fb k0 E D ∧ ∀ n w, D (fw n) w ↔ H n (va k0 w 0) := by
  have dv := Df.va0 k0; have dw := Df.fw' (G := G); have dH := h.d
  -- the value of a formula in terms of its shape
  let D : N → N → Prop := fun a w => (∃ i j, a = At 1 i j ∧ va k0 w i = va k0 w j) ∨
    (∃ i j, a = At 2 i j ∧ E (va k0 w i) (va k0 w j)) ∨
    (a = Neg (At 1 0 (nm 1)) ∧ va k0 w 0 ≠ va k0 w (nm 1)) ∨
    ∃ n, (a = fw n ∧ H n (va k0 w 0)) ∨ (a = r1 (fw n) ∧ (va k0 w 0 ≠ va k0 w (nm 1) → H n (va k0 w 0))) ∨
      (a = r2 (fw n) ∧ (E (va k0 w 0) (va k0 w 0) → va k0 w 0 ≠ va k0 w (nm 1) → H n (va k0 w 0))) ∨
      (a = r3 (fw n) ∧ (E (va k0 w 0) (va k0 w (nm 1)) → E (va k0 w 0) (va k0 w 0) → va k0 w 0 ≠ va k0 w (nm 1) → H n (va k0 w 0)))
  have ai : ∀ {r i j i' j'}, At r i j = At r i' j' → i = i' ∧ j = j' := fun h => pr_inj (tg_inj.mp h).2
  have ii : ∀ {a b c d : N}, Imp a b = Imp c d → a = c ∧ b = d := Imp_inj
  have aI : ∀ {r i j a b}, r < 3 → At r i j ≠ Imp a b := fun h => At_ne_Imp h
  have aA : ∀ {r i j a}, r < 3 → At r i j ≠ All a := fun h => At_ne_All h
  have a12 : ∀ {i j i' j'}, At 1 i j ≠ At 2 i' j' := fun h => tgn (by decide) h
  have aB : ∀ {r i j}, r = 1 ∨ r = 2 → At r i j ≠ Bot := fun h k => by
    rcases h with rfl | rfl <;> exact tgn (by decide) k
  -- fw n is ⊥ or a universal formula
  have shp : ∀ n, fw n = Bot ∨ ∃ m, n = m + 1 ∧ fw n = All (r3 (fw m)) := fun n => by
    rcases cases n with rfl | ⟨n, rfl⟩
    · exact .inl fw_z
    · exact .inr ⟨n, rfl, fw_S n⟩
  have wA : ∀ {r i j n}, r = 1 ∨ r = 2 → At r i j ≠ fw n := by
    intro r i j n hr e
    rcases shp n with h | ⟨m, _, h⟩
    · exact aB hr (e.trans h)
    · exact aA (by omega) (e.trans h)
  have wI : ∀ {a b n}, Imp a b ≠ fw n := by
    intro a b n e
    rcases shp n with h | ⟨m, _, h⟩
    · exact Bot_ne_Imp (e.trans h).symm
    · exact Imp_ne_All (e.trans h)
  have n1 : ∀ {a}, Neg (At 1 0 (nm 1)) = Imp (Neg (At 1 0 (nm 1))) a → False := fun e => aI (by decide) (ii e).1
  have w12 : ∀ {n m}, r1 (fw n) = r2 (fw m) → False := fun e => aI (by decide) (ii e).1.symm
  have w13 : ∀ {n m}, r1 (fw n) = r3 (fw m) → False := fun e => aI (by decide) (ii e).1.symm
  have ne01 : (0 : N) ≠ nm 1 := fun e => absurd (nm_inj (i := 0) (j := 1) e) (by decide)
  have w23 : ∀ {n m}, r2 (fw n) = r3 (fw m) → False := fun e => ne01 (ai (ii e).1).2
  have winj : ∀ n m, fw n = fw m → n = m := by
    refine ind (P := fun n => ∀ m, fw n = fw m → n = m) (by pdf) ?_ ?_
    · intro m e
      rcases cases m with rfl | ⟨m, rfl⟩
      · rfl
      · rw [fw_z, fw_S] at e; exact (Bot_ne_All e).elim
    · intro n ih m e
      rcases cases m with rfl | ⟨m, rfl⟩
      · rw [fw_z, fw_S] at e; exact (Bot_ne_All e.symm).elim
      · rw [fw_S, fw_S] at e
        rw [ih m (ii (ii (ii (All_inj e)).2).2).2]
  -- the value of each shape
  have v1 : ∀ i j w, D (At 1 i j) w ↔ va k0 w i = va k0 w j := by
    refine fun i j w => ⟨?_, fun k => .inl ⟨i, j, rfl, k⟩⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, _⟩ | ⟨e, _⟩ | ⟨n, ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩)
    · obtain ⟨rfl, rfl⟩ := ai e; exact k
    · exact (a12 e).elim
    · exact (aI (by decide) e).elim
    · exact (wA (.inl rfl) e).elim
    all_goals exact (aI (by decide) e).elim
  have v2 : ∀ i j w, D (At 2 i j) w ↔ E (va k0 w i) (va k0 w j) := by
    refine fun i j w => ⟨?_, fun k => .inr (.inl ⟨i, j, rfl, k⟩)⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, k⟩ | ⟨e, _⟩ | ⟨n, ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩)
    · exact (a12 e.symm).elim
    · obtain ⟨rfl, rfl⟩ := ai e; exact k
    · exact (aI (by decide) e).elim
    · exact (wA (.inr rfl) e).elim
    all_goals exact (aI (by decide) e).elim
  have v3 : ∀ w, D (Neg (At 1 0 (nm 1))) w ↔ va k0 w 0 ≠ va k0 w (nm 1) := by
    refine fun w => ⟨?_, fun k => .inr (.inr (.inl ⟨rfl, k⟩))⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, k⟩ | ⟨e, k⟩ | ⟨n, ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩)
    · exact (aI (by decide) e.symm).elim
    · exact (aI (by decide) e.symm).elim
    · exact k
    · exact (wI e).elim
    · exact (n1 e).elim
    · exact (a12 (ii e).1).elim
    · exact (a12 (ii e).1).elim
  have vf : ∀ n w, D (fw n) w ↔ H n (va k0 w 0) := by
    refine fun n w => ⟨?_, fun k => .inr (.inr (.inr ⟨n, .inl ⟨rfl, k⟩⟩))⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, k⟩ | ⟨e, _⟩ | ⟨m, ⟨e, k⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩)
    · exact (wA (.inl rfl) e.symm).elim
    · exact (wA (.inr rfl) e.symm).elim
    · exact (wI e.symm).elim
    · rw [winj n m e]; exact k
    all_goals exact (wI e.symm).elim
  have vr1 : ∀ n w, D (r1 (fw n)) w ↔ (va k0 w 0 ≠ va k0 w (nm 1) → H n (va k0 w 0)) := by
    refine fun n w => ⟨?_, fun k => .inr (.inr (.inr ⟨n, .inr (.inl ⟨rfl, k⟩)⟩))⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, k⟩ | ⟨e, _⟩ | ⟨m, ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, _⟩ | ⟨e, _⟩⟩)
    · exact (aI (by decide) e.symm).elim
    · exact (aI (by decide) e.symm).elim
    · exact (n1 e.symm).elim
    · exact (wI e).elim
    · rw [winj n m (ii e).2]; exact k
    · exact (w12 e).elim
    · exact (w13 e).elim
  have vr2 : ∀ n w, D (r2 (fw n)) w ↔ (E (va k0 w 0) (va k0 w 0) → va k0 w 0 ≠ va k0 w (nm 1) → H n (va k0 w 0)) := by
    refine fun n w => ⟨?_, fun k => .inr (.inr (.inr ⟨n, .inr (.inr (.inl ⟨rfl, k⟩))⟩))⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, k⟩ | ⟨e, _⟩ | ⟨m, ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, _⟩⟩)
    · exact (aI (by decide) e.symm).elim
    · exact (aI (by decide) e.symm).elim
    · exact (a12 (ii e).1.symm).elim
    · exact (wI e).elim
    · exact (w12 e.symm).elim
    · rw [winj n m (ii (ii e).2).2]; exact k
    · exact (w23 e).elim
  have vr3 : ∀ n w, D (r3 (fw n)) w ↔ (E (va k0 w 0) (va k0 w (nm 1)) → E (va k0 w 0) (va k0 w 0) → va k0 w 0 ≠ va k0 w (nm 1) → H n (va k0 w 0)) := by
    refine fun n w => ⟨?_, fun k => .inr (.inr (.inr ⟨n, .inr (.inr (.inr ⟨rfl, k⟩))⟩))⟩
    rintro (⟨i', j', e, k⟩ | ⟨i', j', e, k⟩ | ⟨e, _⟩ | ⟨m, ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩ | ⟨e, k⟩⟩)
    · exact (aI (by decide) e.symm).elim
    · exact (aI (by decide) e.symm).elim
    · exact (a12 (ii e).1.symm).elim
    · exact (wI e).elim
    · exact (w13 e.symm).elim
    · exact (w23 e.symm).elim
    · rw [winj n m (ii (ii (ii e).2).2).2]; exact k
  have vb : ∀ w, ¬ D Bot w := fun w => by rw [← fw_z, vf]; exact h.z _
  refine ⟨D, ⟨by dsimp only [D, r1, r2, r3, Neg]; pdf, vb, fun i j w _ => v1 i j w, fun i j w _ => v2 i j w, ?_, ?_⟩, vf⟩
  · intro a b w f
    rcases f with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ | e | ⟨n, e | e | e | e⟩
    · exact (Bot_ne_Imp e.symm).elim
    · exact (aI (by decide) e.symm).elim
    · exact (aI (by decide) e.symm).elim
    · obtain ⟨rfl, rfl⟩ := ii e
      exact (v3 w).trans ((not_congr (v1 _ _ w)).symm.trans (imp_congr_right fun _ => (iff_false_intro (vb w)).symm))
    · obtain ⟨rfl, rfl⟩ := ii e; exact (vr1 n w).trans (imp_congr (v3 w).symm (vf n w).symm)
    · obtain ⟨rfl, rfl⟩ := ii e; exact (vr2 n w).trans (imp_congr (v2 _ _ w).symm (vr1 n w).symm)
    · obtain ⟨rfl, rfl⟩ := ii e; exact (vr3 n w).trans (imp_congr (v2 _ _ w).symm (vr2 n w).symm)
    · exact (wI e).elim
  · intro a w f
    rcases f with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ | e | ⟨n, e | e | e | e⟩
    · exact (Bot_ne_All e.symm).elim
    · exact (aA (by decide) e.symm).elim
    · exact (aA (by decide) e.symm).elim
    · exact (Imp_ne_All e.symm).elim
    · exact (Imp_ne_All e.symm).elim
    · exact (Imp_ne_All e.symm).elim
    · exact (Imp_ne_All e.symm).elim
    · rw [fw_S] at e
      obtain rfl := All_inj e
      rw [← fw_S, vf, h.s]
      refine forall_congr' fun y => ?_
      rw [vr3]
      have e1 : va k0 (pr (cd y) w) (nm 1) = va k0 w 0 := by rw [nm1]; exact va_1 k0 _ _
      rw [va_z, e1]
end

/-- The axiom: the top rung has at least s rungs below it. -/
noncomputable def chi (s : N) : N := All (Imp (At 2 0 0) (Imp (All (Imp (At 2 0 0) (Imp (At 2 (nm 1) 0) (At 1 (nm 1) 0)))) (Neg (fw s))))
theorem Df.chi' : Df chi := by have := Df.fw' (G := G); unfold chi Neg; pdf
theorem chi_tw (s : N) : Tw Fb 6 (chi s) := by
  have b1 : ∀ i j, Tw Fb 0 (At 1 i j) := fun i j => .inr (.inl ⟨i, j, rfl⟩)
  have b2 : ∀ n i j, Tw Fb n (At 2 i j) := fun n i j => tw_le (Nat.zero_le n) (.inr (.inr (.inl ⟨i, j, rfl⟩)))
  have h1 : Tw Fb 1 (Imp (At 2 (nm 1) 0) (At 1 (nm 1) 0)) := .inr (.inl ⟨_, _, rfl, b2 0 _ _, b1 _ _⟩)
  have h2 : Tw Fb 3 (All (Imp (At 2 0 0) (Imp (At 2 (nm 1) 0) (At 1 (nm 1) 0)))) :=
    .inr (.inr ⟨_, rfl, .inr (.inl ⟨_, _, rfl, b2 1 _ _, h1⟩)⟩)
  have h3 : Tw Fb 1 (Neg (fw s)) := .inr (.inl ⟨_, _, rfl, fb_fw s, .inl rfl⟩)
  exact .inr (.inr ⟨_, rfl, .inr (.inl ⟨_, _, rfl, b2 4 _ _, .inr (.inl ⟨_, _, rfl, h2, tw_le (n := 1) (k := 3) (by omega) h3⟩)⟩)⟩)
theorem chi_true {F : N → Prop} (hF : Cls F) {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth F k0 E D)
    {H : N → K → Prop} (s w : N) (f : F (chi s)) (e : ∀ w, D (fw s) w ↔ H s (va k0 w 0)) :
    D (chi s) w ↔ ∀ x, Top E x → ¬ H s x := by
  have f1 := hF.all f
  have f2 := (hF.imp f1).2
  have f3 := hF.all (hF.imp f2).1
  have f4 := (hF.imp f3).2
  have f5 : ∀ w, D (Neg (fw s)) w ↔ (D (fw s) w → D Bot w) := fun w => t.imp _ _ _ (hF.imp f2).2
  unfold chi
  rw [t.all _ _ f]
  refine forall_congr' fun x => ?_
  rw [t.imp _ _ _ f1, t.imp _ _ _ f2, f5, t.all _ _ (hF.imp f2).1, t.mem _ _ _ (hF.imp f1).1, e, va_z]
  have : (∀ y : K, D (Imp (At 2 0 0) (Imp (At 2 (nm 1) 0) (At 1 (nm 1) 0))) (pr (cd y) (pr (cd x) w))) ↔ ∀ y : K, E y y → E x y → x = y := by
    refine forall_congr' fun y => ?_
    rw [t.imp _ _ _ f3, t.imp _ _ _ f4, t.mem _ _ _ (hF.imp f3).1, t.mem _ _ _ (hF.imp f4).1, t.eq _ _ _ (hF.imp f4).2, nm1]
    simp
  rw [this]
  exact ⟨fun h k => fun l => t.bot (k0 := k0) _ (h k.1 k.2 l), fun h a b l => (h ⟨a, b⟩ l).elim⟩

theorem truth_r3 {F : N → Prop} (hF : Cls F) {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth F k0 E D)
    {b : N} (f : F (r3 b)) (w : N) : D (r3 b) w ↔ (E (va k0 w 0) (va k0 w (nm 1)) → E (va k0 w 0) (va k0 w 0) →
      va k0 w 0 ≠ va k0 w (nm 1) → D b w) := by
  have f2 := (hF.imp f).2; have f1 := (hF.imp f2).2
  have e1 : D (r3 b) w ↔ (D (At 2 0 (nm 1)) w → D (r2 b) w) := t.imp _ _ _ f
  have e2 : D (r2 b) w ↔ (D (At 2 0 0) w → D (r1 b) w) := t.imp _ _ _ f2
  have e3 : D (r1 b) w ↔ (D (Neg (At 1 0 (nm 1))) w → D b w) := t.imp _ _ _ f1
  have e4 : D (Neg (At 1 0 (nm 1))) w ↔ (D (At 1 0 (nm 1)) w → D Bot w) := t.imp _ _ _ (hF.imp f1).1
  rw [e1, e2, e3, e4, t.mem _ _ _ (hF.imp f).1, t.mem _ _ _ (hF.imp f2).1, t.eq _ _ _ (hF.imp (hF.imp f1).1).1, iff_false_intro (t.bot w)]

/-- If σ holds with ladders of every height, then it holds with an endless ladder. -/
theorem ladder (σ : Fml Empty 0) (h : ∀ r : N, ∃ (U : Type) (_ : Cd U) (_ : U) (E : U → U → Prop) (H : N → U → Prop),
      (Dp fun p : U × U => E p.1 p.2) ∧ Ht E H ∧ σ.eval E Empty.elim Fin.elim0 ∧ ∀ x, Top E x → ∀ s ≤ r, ¬ H s x) :
    ∃ (U : Type) (_ : Cd U) (_ : U) (E : U → U → Prop) (H : N → U → Prop),
      (Dp fun p : U × U => E p.1 p.2) ∧ Ht E H ∧ σ.eval E Empty.elim Fin.elim0 ∧ ∀ x, Top E x → ∀ s, ¬ H s x := by
  have dc := Df.chi' (G := G)
  let Q : N → N → Prop := fun r a => a = code σ ∨ ∃ s, s ≤ r ∧ a = chi s
  obtain ⟨d, hd⟩ := tw_code (F := Fb) (.inl rfl) (fun i j => .inr (.inl ⟨i, j, rfl⟩)) (fun i j => .inr (.inr (.inl ⟨i, j, rfl⟩))) σ
  have cF := cTw cFb (d + 6)
  have fσ : Tw Fb (d+6) (code σ) := tw_le (by omega) hd
  have fχ : ∀ s, Tw Fb (d+6) (chi s) := fun s => tw_le (by omega) (chi_tw s)
  have foc : ∀ s, Fml0 (chi s) := fun s => tw_fo (fun _ => fb_fo) _ _ (chi_tw s)
  have c : Con Fml0 fun a => ∃ i, Q i a := by
    refine compact cFo (by dsimp only [Q]; pdf) (fun i j a l h => h.imp_right fun ⟨s, hs, e⟩ => ⟨s, hs.trans l, e⟩) fun r => ?_
    obtain ⟨U, _, u0, E, H, dE, hH, hσ, hx⟩ := h r
    obtain ⟨D, t, e⟩ := truthFb u0 dE hH
    obtain ⟨D', t', e'⟩ := truthTw cFb t (d + 6)
    refine consistent cFo cF (tw_low (fun _ => fb_fo) (.inl rfl) (fun i j => .inr (.inl ⟨i, j, rfl⟩))
      (fun i j => .inr (.inr (.inl ⟨i, j, rfl⟩))) _) (by dsimp only [Q]; pdf) t' ?_
    rintro a (rfl | ⟨s, hs, rfl⟩)
    · exact ⟨fσ, fun w => (t'.sen cF σ fσ w).mpr hσ⟩
    · exact ⟨fχ s, fun w => (chi_true cF t' s w (fχ s) fun w => (e' _ (fb_fw s) w).trans (e s w)).mpr fun x hx' => hx x hx' s hs⟩
  obtain ⟨K, _, k0, E, D, t, ht⟩ := complete cFo (T := fun a => ∃ i, Q i a) (by dsimp only [Q]; pdf)
    (by rintro a ⟨_, rfl | ⟨s, _, rfl⟩⟩; exacts [fo_code σ, foc s]) c
  have dD := t.d; have dw := Df.fw' (G := G); have dE := t.dE cFo
  have ev : ∀ s w, D (fw s) w ↔ D (fw s) (pr (cd (va k0 w 0)) 0) := by
    have key : ∀ s, ∀ w w', va k0 w 0 = va k0 w' 0 → (D (fw s) w ↔ D (fw s) w') := by
      have dv := Df.va0 k0
      refine ind (P := fun s => ∀ w w', va k0 w 0 = va k0 w' 0 → (D (fw s) w ↔ D (fw s) w')) (by pdf) ?_ ?_
      · intro w w' _; rw [fw_z]; exact iff_of_false (t.bot _) (t.bot _)
      · intro s ih w w' e
        have f : Fml0 (All (r3 (fw s))) := fw_S s ▸ fb_fo (fb_fw (s+1))
        have f3 := cFo.all f
        rw [fw_S, t.all _ _ f, t.all _ _ f]
        refine forall_congr' fun y => ?_
        rw [truth_r3 cFo t f3, truth_r3 cFo t f3, ih _ (pr (cd y) w') (by simp), nm1]
        simp only [va_z, va_1, e]
    exact fun s w => key s _ _ (va_z k0 _ _).symm
  refine ⟨K, _, k0, E, fun s x => D (fw s) (pr (cd x) 0), dE, ⟨by pdf, fun x => by rw [fw_z]; exact t.bot _, fun s x => ?_⟩,
    (t.sen cFo σ (fo_code σ) 0).mp (ht _ ⟨0, .inl rfl⟩ 0), fun x hx s => ?_⟩
  · have f : Fml0 (All (r3 (fw s))) := fw_S s ▸ fb_fo (fb_fw (s+1))
    have f3 := cFo.all f
    rw [fw_S, t.all _ _ f]
    refine forall_congr' fun y => ?_
    rw [truth_r3 cFo t f3, ev s, nm1]
    simp only [va_z, va_1]
  · exact (chi_true cFo t (H := fun s x => D (fw s) (pr (cd x) 0)) s 0 (foc s) fun w => ev s w).mp (ht _ ⟨s, .inr ⟨s, le_rfl, rfl⟩⟩ 0) x hx
end PAProof
