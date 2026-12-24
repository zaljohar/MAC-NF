import PAProof.Strat

/-!
# From the six axioms to NF, over a model of PA

The recursion of `ShortList.FinList.decide`, done by induction on formulas in
the sense of N.
-/

namespace PAProof
open ShortList StrictHomogeneity StrictHomogeneity.BoundedBoffa DefinableMaps Sentences
attribute [local irreducible] pr
variable [G : Gnd]

theorem look_lt {l i : N} (h : look l i ≠ 0) : i < l := by
  refine lind (P := fun l => ∀ i, look l i ≠ 0 → i < l) (by pdf) ?_ ?_ l i h
  · intro z hz i h; exact (h (look_not hz i)).elim
  · intro x l ih i h
    rcases cases i with rfl | ⟨i, rfl⟩
    · exact lt_of_le_of_lt (zero_le' x) (lt_pr_left x l)
    · rw [look_S] at h
      exact lt_of_le_of_lt (lt_iff.mp (ih i h)) (lt_pr_right x l)

section
variable {A : Type} [Cd A] {E : A → A → Prop} (h : FinList E) (dE : Dp fun p : A × A => E p.1 p.2)
include h dE
theorem dSg : Dp fun p : A × A => Sg E p.1 p.2 := by unfold Sg; pdf
theorem dPr : Dp fun p : A × A × A => Pr E p.1 p.2.1 p.2.2 := by
  have := dSg h dE; unfold Pr; pdf
theorem dVal : Dp fun p : A × A × A => ShortList.Val E p.1 p.2.1 p.2.2 := by
  have := dPr h dE; unfold ShortList.Val; pdf
theorem dUpd : Dp fun p : A × A × A × A => Upd E p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have := dPr h dE; unfold Upd; pdf
theorem dsi : Df h.si := by
  have := dSg h dE
  exact Df.of_graph (R := fun x u => Sg E u x) (by pdf) fun x a => by rw [h.sg_iff]; exact eq_comm

theorem up_ex : ∃ F : A → N → A, (Df fun p : A × N => F p.1 p.2) ∧ (∀ x, F x 0 = x) ∧
    ∀ x n, F x (n+1) = h.si (F x n) := by
  have := dsi h dE
  exact rec_ex (X := A) (A := A) (a0 := fun x => x) (h := fun _ _ y => h.si y) (by pdf) (by pdf)

/-- The iterated singletons, for all numbers of N. -/
structure Ups (up : A → N → A) (z : A) : Prop where
  d : Df fun p : A × N => up p.1 p.2
  z0 : ∀ x, up x 0 = x
  s : ∀ x n, up x (n+1) = h.si (up x n)
  e : ∀ x, ¬ E x z
omit dE in
theorem Ups.inj {up : A → N → A} {z : A} (u : Ups h up z) {k x y} (e : up x k = up y k) : x = y := by
  have := u.d
  refine ind (P := fun k => ∀ x y, up x k = up y k → x = y) (by pdf) ?_ ?_ k x y e
  · intro x y e; rwa [u.z0, u.z0] at e
  · intro k ih x y e; rw [u.s, u.s] at e; exact ih x y (h.si_inj e)
omit dE in
theorem Ups.cinj {up : A → N → A} {z : A} (u : Ups h up z) {i j} (e : up z i = up z j) : i = j := by
  have := u.d
  have no : ∀ i, up z 0 ≠ up z (i+1) := fun i e => by
    rw [u.z0, u.s] at e; exact u.e _ (e ▸ (h.mem_si _ _).mpr rfl)
  refine ind (P := fun i => ∀ j, up z i = up z j → i = j) (by pdf) ?_ ?_ i j e
  · intro j e
    rcases cases j with rfl | ⟨j, rfl⟩
    · rfl
    · exact (no j e).elim
  · intro i ih j e
    rcases cases j with rfl | ⟨j, rfl⟩
    · exact (no i e.symm).elim
    · rw [u.s, u.s] at e; rw [ih j (h.si_inj e)]

variable {up : A → N → A} {z : A} (u : Ups h up z)
include u
theorem levels (k : N) : ∃ e, ∀ x y, E (h.pr (up x (k+1)) (up y k)) e ↔ E x y := by
  have du := u.d; have dp := dPr h dE
  suffices ∀ k, ∃ e, ∀ x y, (∃ p, Pr E p (up x (k+1)) (up y k) ∧ E p e) ↔ E x y by
    obtain ⟨e, he⟩ := this k
    exact ⟨e, fun x y => (he x y).symm.trans ⟨fun ⟨p, k1, k2⟩ => h.pr_iff.mp k1 ▸ k2, fun k => ⟨_, h.pr_spec _ _, k⟩⟩ |>.symm⟩
  refine fun k => ind (P := fun k => ∃ e, ∀ x y, (∃ p, Pr E p (up x (k+1)) (up y k) ∧ E p e) ↔ E x y)
    (by pdf) ?_ ?_ k
  · obtain ⟨e, he⟩ := h.start
    refine ⟨e, fun x y => ⟨?_, fun k => ⟨_, h.pr_spec _ _, (he _).mpr ⟨x, y, _, h.mem_si x, k, ?_⟩⟩⟩⟩
    · rintro ⟨p, k0, k⟩
      obtain ⟨x', y', v, k1, k2, k3⟩ := (he p).mp k
      rw [h.pr_iff] at k0; subst k0
      obtain ⟨e1, e2⟩ := h.pr_inj (h.pr_iff.mp k3)
      rw [u.s, u.z0] at e1; rw [u.z0] at e2
      obtain rfl : x = x' := h.si_inj (e1.trans (h.sg_iff.mp k1))
      subst e2; exact k2
    · rw [u.s, u.z0, u.z0]; exact h.pr_spec _ _
  · rintro k ⟨e, he⟩
    obtain ⟨f, hf⟩ := h.raise e
    refine ⟨f, fun x y => ⟨?_, fun l => ?_⟩⟩
    · rintro ⟨p, k0, k⟩
      obtain ⟨a, b, q, a', b', k1, k2, k3, k4, k5⟩ := (hf p).mp k
      rw [h.pr_iff] at k0; subst k0
      obtain ⟨e1, e2⟩ := h.pr_inj (h.pr_iff.mp k5)
      rw [u.s] at e1 e2
      obtain rfl := h.si_inj (e1.trans (h.sg_iff.mp k3))
      obtain rfl := h.si_inj (e2.trans (h.sg_iff.mp k4))
      exact (he x y).mp ⟨q, k1, k2⟩
    · obtain ⟨q, k1, k2⟩ := (he x y).mpr l
      refine ⟨_, h.pr_spec _ _, (hf _).mpr ⟨_, _, q, _, _, k1, k2, h.mem_si _, h.mem_si _, ?_⟩⟩
      rw [u.s x (k+1), u.s y k]; exact h.pr_spec _ _

theorem range (k : N) : ∃ K, ∀ y, E y K ↔ ∃ x, y = up x k := by
  have du := u.d
  refine ind (P := fun k => ∃ K, ∀ y, E y K ↔ ∃ x, y = up x k) (by pdf) ?_ ?_ k
  · obtain ⟨V, hV⟩ := h.imp z z
    exact ⟨V, fun y => (hV y).trans ⟨fun _ => ⟨y, (u.z0 y).symm⟩, fun _ => id⟩⟩
  · rintro k ⟨K, hK⟩
    obtain ⟨X, hX⟩ := h.image K
    refine ⟨X, fun y => (hX y).trans ⟨?_, ?_⟩⟩
    · rintro ⟨v, k1, k2⟩
      obtain ⟨x, rfl⟩ := (hK v).mp k1; exact ⟨x, by rw [u.s]; exact h.sg_iff.mp k2⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, (hK _).mpr ⟨x, rfl⟩, by rw [u.s]; exact h.mem_si _⟩

theorem lowers (k : N) (s : A) : ∃ X, ∀ x, E x X ↔ E (up x k) s := by
  have du := u.d
  refine ind (P := fun k => ∀ s, ∃ X, ∀ x, E x X ↔ E (up x k) s) (by pdf) ?_ ?_ k s
  · exact fun s => ⟨s, fun x => by rw [u.z0]⟩
  · intro k ih s
    obtain ⟨s', hs⟩ := h.lower s
    obtain ⟨X, hX⟩ := ih s'
    refine ⟨X, fun x => (hX x).trans ((hs _).trans ⟨?_, fun l => ⟨_, h.mem_si _, by rwa [u.s] at l⟩⟩)⟩
    rintro ⟨v, k1, k2⟩; rw [h.sg_iff.mp k1] at k2; rw [u.s]; exact k2

theorem store {f : N → A} (df : Df f) (m : N) : ∃ a, ∀ i < m, ShortList.Val E a (up z i) (f i) := by
  have du := u.d; have dv := dVal h dE
  refine ind (P := fun m => ∃ a, ∀ i < m, ShortList.Val E a (up z i) (f i)) (by pdf) ?_ ?_ m
  · exact ⟨z, fun i hi => absurd hi (not_lt.mpr (zero_le' i))⟩
  · rintro m ⟨a, ha⟩
    obtain ⟨b, hb⟩ := h.upd a (up z m) (f m)
    refine ⟨b, fun i hi => ?_⟩
    rcases (lt_succ.mp hi).lt_or_eq with k | rfl
    · exact h.upd_ne hb (fun e => k.ne (u.cinj h e)) (ha i k)
    · exact h.upd_same hb

variable {k0 : A} {D : N → N → Prop} (t : Truth Fml0 k0 E D)
include t
/-- a stores the values w of the variables, raised to one type M. -/
def Sto (_ : FinList E) (up : A → N → A) (z k0 : A) (τ l M : N) (a : A) (w : N) : Prop :=
  ∀ i j s r, look τ i = s + 1 → i + j + 1 = l → s + r = M → ShortList.Val E a (up z j) (up (va k0 w i) r)
theorem decide (φ τ : N) (st : St φ τ) (l : N) (hl : ∀ i, look τ i ≠ 0 → i < l) :
    ∃ N0, ∀ M, N0 ≤ M → ∃ s, ∀ a w, Sto h up z k0 τ l M a w → (E a s ↔ D φ w) := by
  have du := u.d; have dv := dVal h dE; have da := Df.va0 k0; have dD := t.d; have dF := dFo
  unfold Sto
  refine (St.ind (P := fun φ τ => Fml0 φ ∧ ∀ l, (∀ i, look τ i ≠ 0 → i < l) → ∃ N0, ∀ M, N0 ≤ M → ∃ s, ∀ a w,
    (∀ i j s r, look τ i = s + 1 → i + j + 1 = l → s + r = M → ShortList.Val E a (up z j) (up (va k0 w i) r)) →
    (E a s ↔ D φ w)) (by pdf) ?_ ?_ ?_ ?_ ?_ st).2 l hl
  · exact fun τ => ⟨fo_bot, fun l _ => ⟨0, fun _ _ => ⟨z, fun a w _ => iff_of_false (u.e a) (t.bot w)⟩⟩⟩
  · intro i j τ s hi hj
    refine ⟨fo_eq _ _, fun l hl => ⟨s, fun M hM => ?_⟩⟩
    obtain ⟨r, hr⟩ := le_def.mp hM
    obtain ⟨i', hi'⟩ := le_def.mp (lt_iff.mp (hl i (by rw [hi]; exact (lt_succ.mpr (zero_le' s)).ne')))
    obtain ⟨j', hj'⟩ := le_def.mp (lt_iff.mp (hl j (by rw [hj]; exact (lt_succ.mpr (zero_le' s)).ne')))
    obtain ⟨S, hS⟩ := h.equal (up z i') (up z j')
    refine ⟨S, fun a w hv => (hS a).trans ?_⟩
    rw [t.eq _ _ _ (fo_eq _ _)]
    have vi := hv i i' s r hi (by rw [← hi']; ring) hr
    have vj := hv j j' s r hj (by rw [← hj']; ring) hr
    constructor
    · rintro ⟨y, k1, k2⟩
      exact u.inj h ((h.val_uniq vi k1).trans (h.val_uniq k2 vj))
    · intro e; exact ⟨_, vi, e ▸ vj⟩
  · intro i j τ s hi hj
    refine ⟨fo_at _ _, fun l hl => ⟨s+1, fun M hM => ?_⟩⟩
    obtain ⟨r, hr⟩ := le_def.mp hM
    obtain ⟨i', hi'⟩ := le_def.mp (lt_iff.mp (hl i (by rw [hi]; exact (lt_succ.mpr (zero_le' s)).ne')))
    obtain ⟨j', hj'⟩ := le_def.mp (lt_iff.mp (hl j (by rw [hj]; exact (lt_succ.mpr (zero_le' _)).ne')))
    obtain ⟨e, he⟩ := levels h dE u r
    obtain ⟨S, hS⟩ := h.member e (up z i') (up z j')
    refine ⟨S, fun a w hv => (hS a).trans ?_⟩
    rw [t.mem _ _ _ (fo_at _ _)]
    have vi := hv i i' s (r+1) hi (by rw [← hi']; ring) (by rw [← hr]; ring)
    have vj := hv j j' (s+1) r hj (by rw [← hj']; ring) hr
    refine Iff.trans ?_ (he _ _)
    constructor
    · rintro ⟨x, y, p, k1, k2, k3, k4⟩
      rw [h.pr_iff.mp k3, ← h.val_uniq vi k1, ← h.val_uniq vj k2] at k4; exact k4
    · exact fun k => ⟨_, _, _, vi, vj, h.pr_spec _ _, k⟩
  · rintro a b τ ⟨fa, ih⟩ ⟨fb, ig⟩
    refine ⟨fo_imp fa fb, fun l hl => ?_⟩
    obtain ⟨n1, h1⟩ := ih l hl
    obtain ⟨n2, h2⟩ := ig l hl
    refine ⟨max n1 n2, fun M hM => ?_⟩
    obtain ⟨s1, k1⟩ := h1 M (le_trans (le_max_left _ _) hM)
    obtain ⟨s2, k2⟩ := h2 M (le_trans (le_max_right _ _) hM)
    obtain ⟨S, hS⟩ := h.imp s1 s2
    refine ⟨S, fun x w hv => (hS x).trans ?_⟩
    rw [t.imp _ _ _ (fo_imp fa fb)]
    exact imp_congr (k1 x w hv) (k2 x w hv)
  · rintro a τ s ⟨fa, ih⟩
    refine ⟨fo_all fa, fun l hl => ?_⟩
    obtain ⟨n1, h1⟩ := ih (l+1) fun i hi => by
      rcases cases i with rfl | ⟨i, rfl⟩
      · exact lt_succ.mpr (zero_le' l)
      · rw [look_S] at hi; exact add_lt_add_left (hl i hi) 1
    refine ⟨max n1 s, fun M hM => ?_⟩
    obtain ⟨s1, k1⟩ := h1 M (le_trans (le_max_left _ _) hM)
    obtain ⟨r, hr⟩ := le_def.mp (le_trans (le_max_right _ _) hM)
    obtain ⟨K, hK⟩ := range h dE u r
    obtain ⟨S, hS⟩ := h.every K s1 (up z l)
    refine ⟨S, fun x w hv => (hS x).trans ?_⟩
    rw [t.all _ _ (fo_all fa)]
    have sto : ∀ y b, Upd E b x (up z l) (up y r) → (E b s1 ↔ D a (pr (cd y) w)) := by
      intro y b hb
      refine k1 b _ fun i j s' r' e1 e2 e3 => ?_
      rcases cases i with rfl | ⟨i, rfl⟩
      · rw [look_z] at e1
        obtain rfl := add_right_cancel e1
        obtain rfl := add_left_cancel (e3.trans hr.symm)
        rw [zero_add] at e2
        rw [add_right_cancel e2, va_z]; exact h.upd_same hb
      · rw [look_S] at e1; rw [va_S]
        have e2 : i + j + 1 = l := add_right_cancel (b := 1) (by rw [← e2]; ring)
        exact h.upd_ne hb (fun e => absurd (u.cinj h e) (ne_of_lt (by
          rw [← e2]; exact lt_succ.mpr ⟨i, by ring⟩))) (hv i j s' r' e1 e2 e3)
    constructor
    · intro k y
      obtain ⟨b, hb⟩ := h.upd x (up z l) (up y r)
      exact (sto y b hb).mp (k _ ((hK _).mpr ⟨y, rfl⟩) b hb)
    · intro k y hy b hb
      obtain ⟨y, rfl⟩ := (hK y).mp hy
      exact (sto y b hb).mpr (k y)

/-- Comprehension for every stratified formula in the sense of N. -/
theorem compr (φ τ s : N) (st : St φ (pr (s+1) (pr 0 τ))) (w : N) :
    ∃ X, ∀ x, E x X ↔ D φ (pr (cd x) (pr (cd X) w)) := by
  have du := u.d; have da := Df.va0 k0; have db := Df.sb0 (G := G)
  let T := pr (s+1) (pr 0 τ)
  obtain ⟨l, hl⟩ : ∃ l, ∀ i, look T i ≠ 0 → i < l + 1 := ⟨T, fun i hi => (look_lt hi).trans (lt_succ.mpr le_rfl)⟩
  obtain ⟨M, hM⟩ := decide h dE u t φ T st (l+1) hl
  obtain ⟨S, hS⟩ := hM (max M s) (le_max_left _ _)
  obtain ⟨r, hr⟩ := le_def.mp (le_max_right M s)
  -- the value stored at address j < l belongs to variable l - j
  obtain ⟨a, ha⟩ := store h dE u (f := fun j => up (va k0 (pr 0 (pr 0 w)) (sb l j)) (sb (max M s + 1) (look T (sb l j))))
    (by pdf) l
  obtain ⟨Y, hY⟩ := h.slice a (up z l) S
  obtain ⟨X, hX⟩ := lowers h dE u r Y
  refine ⟨X, fun x => (hX x).trans ((hY _).trans ?_)⟩
  have key : ∀ b, Upd E b a (up z l) (up x r) → (E b S ↔ D φ (pr (cd x) (pr (cd X) w))) := by
    intro b hb
    refine hS b _ fun i j s' r' e1 e2 e3 => ?_
    rcases cases i with rfl | ⟨i, rfl⟩
    · rw [look_z] at e1
      obtain rfl := add_right_cancel e1
      obtain rfl := add_left_cancel (e3.trans hr.symm)
      rw [zero_add] at e2
      rw [add_right_cancel e2, va_z]; exact h.upd_same hb
    · rcases cases i with rfl | ⟨i, rfl⟩
      · rw [look_S, look_z] at e1; exact absurd e1.symm (lt_succ.mpr (zero_le' _)).ne'
      · have e2 : j + (i + 1 + 1) = l + 0 := by
          have : i + 1 + 1 + j = l := add_right_cancel (b := 1) e2
          rw [← this]; ring
        rw [add_zero] at e2
        have := ha j (by rw [← e2]; exact lt_iff.mpr ⟨i + 1, by ring⟩)
        rw [← e2, sb_add, e1, ← e3, show s' + r' + 1 = (s' + 1) + r' by ring, sb_add, va_S, va_S] at this
        rw [va_S, va_S]
        exact h.upd_ne hb (fun e => absurd (u.cinj h e) (ne_of_lt (by
          rw [← e2]; exact lt_iff.mpr ⟨i + 1, by ring⟩))) this
  constructor
  · rintro ⟨b, hb, k⟩; exact (key b hb).mp k
  · intro k
    obtain ⟨b, hb⟩ := h.upd a (up z l) (up x r)
    exact ⟨b, hb, (key b hb).mpr k⟩
end

/-- The six axioms as one sentence. -/
noncomputable def six : Fml Empty 0 := Classical.choose (sentence rSix)
theorem six_says : Says six Six := Classical.choose_spec (sentence rSix)

/-- In every model of PA: if the six axioms are consistent, so is NF. -/
theorem nf_of_six (c : Con Fml0 fun a => a = code six) : Con Fml0 AxNF := by
  obtain ⟨K, _, k0, E, D, t, h6⟩ := std_model c
  have h := list_of_six ((six_says K E).mp h6)
  have dE := t.dE cFo
  obtain ⟨z, hz⟩ := h.empty
  obtain ⟨up, d, u0, us⟩ := up_ex h dE
  have u : Ups h up z := ⟨d, u0, us, hz⟩
  refine sound cFo t dNF fun a ha => ?_
  rcases axNF_iff.mp ha with rfl | ⟨b, s, τ, rfl, st⟩
  · refine ⟨fo_code _, fun w => (t.sen cFo _ (fo_code _) w).mpr ?_⟩
    simpa [extensionalitySentence, Fml.eval, Atom.eval, Fin.snoc, Extensional] using h.ext
  · have f := st.fo
    have f1 := fo_iff (fo_at 0 (nm 1)) f
    have f2 := fo_ex (fo_all f1)
    refine ⟨f2, fun w => (t.exi cFo f2).mpr ?_⟩
    obtain ⟨X, hX⟩ := compr h dE u t b τ s st w
    refine ⟨X, (t.all _ _ (fo_all f1)).mpr fun x => (t.iff cFo f1).mpr ?_⟩
    rw [t.mem _ _ _ (fo_at _ _), nm1, va_z, va_1, va_z]; exact hX x
end PAProof
