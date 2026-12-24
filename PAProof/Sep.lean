import PAProof.Sat
import BoffaF.OriginalNF

/-! # Separation in the union of the levels, and Mac -/

namespace PAProof.Up
open ExactMac PAProof ShortList
variable [G : PAProof.Gnd] [W : Typed.Gnd] [cU : Cd Typed.U] [dE : DE]

theorem sb_ctx {x y l : N} (h : x + y + 1 = l) : sb l (x+1) = y := by
  rw [← h, show x + y + 1 = (x + 1) + y by ring, sb_add]
/-- a stores representatives at level i of the first l entries of w. -/
def Rep (i l : N) (a : U) (w : N) : Prop := ∀ x y, x + y + 1 = l →
  ∃ t, ShortList.Val E a (ad y) t ∧ E t (A i) ∧ j i t = va z0 w x
theorem dRep : Dp fun p : (N × N) × U × N => Rep p.1.1 p.1.2 p.2.1 p.2.2 := by
  have := Df.va0 (z0 (W := W)); unfold Rep; pdf
@[pdf] theorem Dp.Rep' {X : Type} [Cd X] {f g k : X → N} {h : X → U} (a : Df f) (b : Df g) (c : Df h) (d : Df k) :
    Dp fun x => Rep (f x) (g x) (h x) (k x) := Dp.comp dRep ((a.pair b).pair (c.pair d))
theorem Rep.at {i l x : N} {a : U} {w : N} (h : Rep i l a w) (hx : x < l) :
    ∃ t, ShortList.Val E a (ad (sb l (x+1))) t ∧ E t (A i) ∧ j i t = va z0 w x := by
  obtain ⟨y, hy⟩ := le_def.mp (lt_iff.mp hx)
  have q : x + y + 1 = l := by rw [← hy]; ring
  rw [sb_ctx q]; exact h x y q
theorem Rep.up {i l : N} {a b t : U} {w : N} (h : Rep i l a w) (k : Upd E b a (ad l) t) (ht : E t (A i)) :
    Rep i (l+1) b (pr (cd (j i t)) w) := by
  have F := fl (W := W)
  intro x y e
  have e := add_right_cancel e
  rcases cases x with rfl | ⟨x, rfl⟩
  · rw [zero_add] at e; subst e
    exact ⟨t, F.upd_same k, ht, (va_z _ _ _).symm⟩
  · have q : x + y + 1 = l := by rw [← e]; ring
    obtain ⟨u, h1, h2, h3⟩ := h x y q
    refine ⟨u, F.upd_ne k (fun e' => ?_) h1, h2, by rw [va_S]; exact h3⟩
    exact absurd (ad_inj e') (ne_of_lt (by rw [← q]; exact lt_succ.mpr (le_def.mpr ⟨x, by ring⟩)))

theorem lo_exists (w l : N) : ∃ i, ∀ x < l, ∃ t, E t (A i) ∧ j i t = va z0 w x := by
  have := Df.va0 (z0 (W := W))
  refine ind (P := fun l => ∃ i, ∀ x < l, ∃ t, E t (A i) ∧ j i t = va z0 w x) (by pdf) ?_ ?_ l
  · exact ⟨0, fun x h => absurd h (not_lt.mpr (zero_le' x))⟩
  · rintro l ⟨i, h⟩
    obtain ⟨k, hk⟩ := j_high (va z0 w l)
    refine ⟨i + k, fun x hx => ?_⟩
    rcases (lt_succ.mp hx).lt_or_eq with q | rfl
    · obtain ⟨t, h1, h2⟩ := h x q; exact ⟨_, rs_in h1 k, (j_rs h1 k).trans h2⟩
    · obtain ⟨t, h1, h2⟩ := hk (i + k) (le_def.mpr ⟨i, by ring⟩); exact ⟨t, h1, h2.symm⟩
theorem rep_ex (w l : N) : ∃ i a, Rep i l a w := by
  have := Df.va0 (z0 (W := W))
  obtain ⟨i, h⟩ := lo_exists w l
  obtain ⟨f, df, hf⟩ := skolem (X := N) (A := U)
    (R := fun y t => ∀ x, x + y + 1 = l → E t (A i) ∧ j i t = va z0 w x) (by pdf) fun y => by
      by_cases c : ∃ x, x + y + 1 = l
      · obtain ⟨x, hx⟩ := c
        obtain ⟨t, ht⟩ := h x (by rw [← hx]; exact lt_succ.mpr (le_def.mpr ⟨y, rfl⟩))
        refine ⟨t, fun x' hx' => ?_⟩
        rw [add_right_cancel (add_right_cancel (hx'.trans hx.symm))]; exact ht
      · exact ⟨c0, fun x hx => (c ⟨x, hx⟩).elim⟩
  obtain ⟨a, ha⟩ := store fl dEU ups df l
  exact ⟨i, a, fun x y e => ⟨f y, ha y (by rw [← e]; exact lt_succ.mpr (le_def.mpr ⟨x, by ring⟩)), hf y x e⟩⟩

theorem at_lt {r : ℕ} {x y l : N} (h : At r x y < l) : x < l ∧ y < l :=
  ⟨((lt_pr_left x y).trans (lt_tg r _)).trans h, ((lt_pr_right x y).trans (lt_tg r _)).trans h⟩
section
variable {i l : N} {a : U} {w : N} (h : Rep i l a w)
include h
theorem r_eq {x y : N} (hx : x < l) (hy : y < l) : E a (ss i (At 1 x y) l) ↔ va z0 w x = va z0 w y := by
  have F := fl (W := W)
  obtain ⟨t, h1, h2, h3⟩ := h.at hx; obtain ⟨u, k1, k2, k3⟩ := h.at hy
  rw [ss_eq, ← h3, ← k3]
  constructor
  · rintro ⟨v, e1, e2⟩; rw [F.val_uniq h1 e1, F.val_uniq k1 e2]
  · intro e; exact ⟨t, h1, j_inj h2 k2 e ▸ k1⟩
theorem r_me {x y : N} (hx : x < l) (hy : y < l) : (∃ t u p, ShortList.Val E a (ad (sb l (x+1))) t ∧
    ShortList.Val E a (ad (sb l (y+1))) u ∧ Pr E p t u ∧ E p (Q i)) ↔ Me (va z0 w x) (va z0 w y) := by
  have F := fl (W := W)
  obtain ⟨t, h1, h2, h3⟩ := h.at hx; obtain ⟨u, k1, k2, k3⟩ := h.at hy
  rw [← h3, ← k3, me_pt h2 k2]
  unfold Rel; rw [← pr_kp]
  constructor
  · rintro ⟨t', u', p, e1, e2, e3, e4⟩
    rw [F.pr_iff.mp e3, ← F.val_uniq h1 e1, ← F.val_uniq k1 e2] at e4; exact e4
  · exact fun e => ⟨t, u, _, h1, k1, F.pr_spec _ _, e⟩
theorem r_all {y f : N} (hy : y < l) : E a (ss i (All (Imp (At 2 0 (y+1)) f)) l) ↔
    ∀ t, E t (A i) → Me (j i t) (va z0 w y) → ∀ b, Upd E b a (ad l) t → E b (ss i f (l+1)) := by
  rw [ss_all]
  refine forall_congr' fun t => ⟨fun k ht hm b hb => k ht b hb ?_, fun k ht b hb hm => k ht ?_ b hb⟩
  all_goals
    have r := (h.up hb ht)
    have m := r_me r (x := 0) (y := y+1) (lt_succ.mpr (zero_le' l)) (add_lt_add_left hy 1)
    rw [va_z, va_S, sb_ctx (x := 0) (y := l) (by rw [zero_add]), show sb (l+1) (y+1+1) = sb l (y+1) from ?_] at m
  · exact m.mpr hm
  · obtain ⟨c, hc⟩ := le_def.mp (lt_iff.mp hy)
    rw [sb_ctx (y := c) (by rw [← hc]), ← hc, sb_add]
  · exact m.mp hm
  · obtain ⟨c, hc⟩ := le_def.mp (lt_iff.mp hy)
    rw [sb_ctx (y := c) (by rw [← hc]), ← hc, sb_add]
end
/-- The answer does not depend on the level or on the representatives. -/
theorem indep {f : N} (hf : B0 f) : ∀ w i l a i' l' a', f < l → f < l' → Rep i l a w → Rep i' l' a' w →
    (E a (ss i f l) ↔ E a' (ss i' f l')) := by
  have F := fl (W := W)
  refine B0.ind (P := fun f => ∀ w i l a i' l' a', f < l → f < l' → Rep i l a w → Rep i' l' a' w →
    (E a (ss i f l) ↔ E a' (ss i' f l'))) (by pdf) ?_ ?_ ?_ ?_ ?_ hf
  · intro w i l a i' l' a' _ _ _ _; exact iff_of_false (ss_bot _ _ _) (ss_bot _ _ _)
  · intro x y w i l a i' l' a' h h' r r'
    rw [r_eq r (at_lt h).1 (at_lt h).2, r_eq r' (at_lt h').1 (at_lt h').2]
  · intro x y w i l a i' l' a' h h' r r'
    rw [ss_mem, ss_mem, r_me r (at_lt h).1 (at_lt h).2, r_me r' (at_lt h').1 (at_lt h').2]
  · intro f g ih ig w i l a i' l' a' h h' r r'
    rw [ss_imp, ss_imp, ih w i l a i' l' a' ((lt_Imp1 _ _).trans h) ((lt_Imp1 _ _).trans h') r r',
      ig w i l a i' l' a' ((lt_Imp2 _ _).trans h) ((lt_Imp2 _ _).trans h') r r']
  · intro y f ih w
    have q : f < All (Imp (At 2 0 (y+1)) f) := (lt_Imp2 _ _).trans (lt_All _)
    have qy : y < All (Imp (At 2 0 (y+1)) f) := (lt_succ.mpr le_rfl).trans
      ((at_lt (lt_Imp1 (At 2 0 (y+1)) f)).2.trans (lt_All _))
    have half : ∀ i l a i' l' a', All (Imp (At 2 0 (y+1)) f) < l → All (Imp (At 2 0 (y+1)) f) < l' →
        Rep i l a w → Rep i' l' a' w → E a (ss i (All (Imp (At 2 0 (y+1)) f)) l) →
        E a' (ss i' (All (Imp (At 2 0 (y+1)) f)) l') := by
      intro i l a i' l' a' h h' r r' k
      rw [r_all r (qy.trans h)] at k
      rw [r_all r' (qy.trans h')]
      intro t' ht' hm b' hb'
      obtain ⟨u, _, h2, h3⟩ := r.at (qy.trans h)
      rw [← h3] at hm
      obtain ⟨t, ht, e⟩ := (me_same h2 _).mp hm
      have ht := (mem_e.mp ht).1
      obtain ⟨b, hb⟩ := F.upd a (ad l) t
      have k := k t ht (by rw [← e, ← h3]; exact hm) b hb
      have r1 := r.up hb ht
      rw [← e] at r1
      exact (ih _ _ _ _ _ _ _ ((q.trans h).trans (lt_succ.mpr le_rfl)) ((q.trans h').trans (lt_succ.mpr le_rfl)) r1 (r'.up hb' ht')).mp k
    intro i l a i' l' a' h h' r r'
    exact ⟨half i l a i' l' a' h h' r r', half i' l' a' i l a h' h r' r⟩

/-- Truth of bounded formulas in the union. -/
def Tr (f w : N) : Prop := ∃ i l a, f < l ∧ Rep i l a w ∧ E a (ss i f l)
theorem tr_at {f : N} (hf : B0 f) {i l a w} (h : f < l) (r : Rep i l a w) : Tr f w ↔ E a (ss i f l) :=
  ⟨fun ⟨i', l', a', h', r', k⟩ => (indep hf w i' l' a' i l a h' h r' r).mp k, fun k => ⟨i, l, a, h, r, k⟩⟩
theorem truth_b0 : Truth B0 (z0 (W := W)) Me Tr := by
  have F := fl (W := W)
  have ex : ∀ f w, ∃ i l a, f < l ∧ Rep i l a w := fun f w => by
    obtain ⟨i, a, r⟩ := rep_ex w (f+1); exact ⟨i, _, a, lt_succ.mpr le_rfl, r⟩
  refine ⟨by unfold Tr; pdf, fun w ⟨i, l, a, _, _, k⟩ => ss_bot _ _ _ k, fun x y w hf => ?_, fun x y w hf => ?_,
    fun f g w hf => ?_, fun f w hf => ?_⟩
  · obtain ⟨i, l, a, h, r⟩ := ex (At 1 x y) w
    rw [tr_at hf h r, r_eq r (at_lt h).1 (at_lt h).2]
  · obtain ⟨i, l, a, h, r⟩ := ex (At 2 x y) w
    rw [tr_at hf h r, ss_mem, r_me r (at_lt h).1 (at_lt h).2]
  · obtain ⟨i, l, a, h, r⟩ := ex (Imp f g) w
    obtain ⟨h1, h2⟩ := cB0.imp hf
    rw [tr_at hf h r, tr_at h1 ((lt_Imp1 _ _).trans h) r, tr_at h2 ((lt_Imp2 _ _).trans h) r, ss_imp]
  · obtain ⟨y, f, e, h0⟩ : ∃ y g, f = Imp (At 2 0 (y+1)) g ∧ B0 g := by
      rcases hf.inv with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ | ⟨b, c, e, _⟩ | ⟨i, b, e, k⟩
      · exact (tgn (by decide) e).elim
      · exact (tgn (by decide) e).elim
      · exact (tgn (by decide) e).elim
      · exact (Imp_ne_All e.symm).elim
      · exact ⟨i, b, All_inj e, k⟩
    subst e
    obtain ⟨i, l, a, h, r⟩ := ex (All (Imp (At 2 0 (y+1)) f)) w
    have q : f < All (Imp (At 2 0 (y+1)) f) := (lt_Imp2 _ _).trans (lt_All _)
    have qy : y < l := ((lt_succ.mpr le_rfl).trans
      ((at_lt (lt_Imp1 (At 2 0 (y+1)) f)).2.trans (lt_All _))).trans h
    have step : ∀ c, Tr (Imp (At 2 0 (y+1)) f) (pr (cd c) w) ↔ (Me c (va z0 w y) → Tr f (pr (cd c) w)) := by
      intro c
      obtain ⟨i, l, a, h, r⟩ := ex (Imp (At 2 0 (y+1)) f) (pr (cd c) w)
      have g := (lt_Imp1 _ _).trans h
      rw [tr_at (b_imp (b_at _ _) h0) h r, tr_at h0 ((lt_Imp2 _ _).trans h) r, ss_imp, ss_mem,
        r_me r (at_lt g).1 (at_lt g).2, va_z, va_S]
    simp only [step]
    rw [tr_at hf h r, r_all r qy]
    constructor
    · intro k c hc
      obtain ⟨u, _, h2, h3⟩ := r.at qy
      obtain ⟨t, ht, e⟩ := (me_same h2 c).mp (by rw [h3]; exact hc)
      have ht := (mem_e.mp ht).1
      obtain ⟨b, hb⟩ := F.upd a (ad l) t
      rw [e]
      exact ⟨i, l+1, b, (q.trans h).trans (lt_succ.mpr le_rfl), r.up hb ht, k t ht (e ▸ hc) b hb⟩
    · intro k t ht hm b hb
      exact (tr_at h0 ((q.trans h).trans (lt_succ.mpr le_rfl)) (r.up hb ht)).mp (k _ hm)

/-- Only the marked variables matter. -/
theorem relv {f τ : N} (h : Dl f τ) : ∀ w w', (∀ x, look τ x = 1 → va z0 w x = va z0 w' x) → (Tr f w ↔ Tr f w') := by
  have t := truth_b0 (W := W)
  have := t.d; have := Df.va0 (z0 (W := W)); have := dB0
  refine (Dl.ind (P := fun f τ => B0 f ∧ ∀ w w', (∀ x, look τ x = 1 → va z0 w x = va z0 w' x) → (Tr f w ↔ Tr f w'))
    (by pdf) ?_ ?_ ?_ ?_ ?_ h).2
  · exact fun τ => ⟨b_bot, fun w w' _ => iff_of_false (t.bot _) (t.bot _)⟩
  · intro i j τ hi hj
    refine ⟨b_eq _ _, fun w w' h => ?_⟩
    rw [t.eq _ _ _ (b_eq _ _), t.eq _ _ _ (b_eq _ _), h i hi, h j hj]
  · intro i j τ hi hj
    refine ⟨b_at _ _, fun w w' h => ?_⟩
    rw [t.mem _ _ _ (b_at _ _), t.mem _ _ _ (b_at _ _), h i hi, h j hj]
  · rintro a b τ ⟨ha, ih⟩ ⟨hb, ig⟩
    refine ⟨b_imp ha hb, fun w w' h => ?_⟩
    rw [t.imp _ _ _ (b_imp ha hb), t.imp _ _ _ (b_imp ha hb), ih w w' h, ig w w' h]
  · rintro i a τ hi ⟨ha, ih⟩
    refine ⟨b_all ha, fun w w' h => ?_⟩
    rw [t.all _ _ (b_all ha), t.all _ _ (b_all ha)]
    have q := b_imp (b_at 0 (i+1)) ha
    refine forall_congr' fun x => ?_
    rw [t.imp _ _ _ q, t.imp _ _ _ q, t.mem _ _ _ (b_at _ _), t.mem _ _ _ (b_at _ _), va_z, va_z, va_S, va_S, h i hi]
    refine imp_congr Iff.rfl (ih _ _ fun y hy => ?_)
    rcases cases y with rfl | ⟨y, rfl⟩
    · rw [va_z, va_z]
    · rw [look_S] at hy; rw [va_S, va_S]; exact h y hy

/-- Separation for every bounded formula in the sense of N. -/
theorem sep {f τ : N} (h : Dl f (pr 1 (pr 0 τ))) (w : N) :
    ∃ X, ∀ x, Me x X ↔ Me x (va z0 w 0) ∧ Tr f (pr (cd x) (pr (cd X) w)) := by
  have F := fl (W := W)
  let w0 := pr (cd (z0 (W := W))) w
  obtain ⟨i, a, r⟩ := rep_ex w0 (f + 1 + 1)
  have l1 : (1 : N) < f + 1 + 1 := by
    have := lt_succ.mpr (lt_iff.mp (lt_succ.mpr (zero_le' f))); rwa [zero_add] at this
  obtain ⟨u, _, h2, h3⟩ := r.at l1
  obtain ⟨Y, hY⟩ := F.slice a (ad (f+1+1)) (ss i f (f+1+1+1))
  have d1 := dMem (A i) (e i u)
  have d2 := dMem (A i) Y
  obtain ⟨X, k1, k2⟩ := col (d1.and d2)
  refine ⟨j (i+1) X, fun x => ?_⟩
  have low : f < f + 1 + 1 + 1 := ((lt_succ.mpr le_rfl).trans (lt_succ.mpr le_rfl)).trans (lt_succ.mpr le_rfl)
  have e1 : va z0 w0 1 = va z0 w 0 := va_1 _ _ _
  rw [e1] at h3
  rw [me_set (A_S.mpr k1), ← h3, me_same h2]
  have key : ∀ t, E t (A i) → (E t Y ↔ Tr f (pr (cd (j i t)) (pr (cd (j (i+1) X)) w))) := by
    intro t ht
    have : Tr f (pr (cd (j i t)) (pr (cd (j (i+1) X)) w)) ↔ Tr f (pr (cd (j i t)) w0) := by
      refine relv h _ _ fun y hy => ?_
      rcases cases y with rfl | ⟨y, rfl⟩
      · rw [va_z, va_z]
      · rw [look_S] at hy
        rcases cases y with rfl | ⟨y, rfl⟩
        · rw [look_z] at hy
          exact absurd hy (ne_of_lt (by have := lt_succ.mpr (le_refl (0:N)); rwa [zero_add] at this))
        · simp only [w0, va_S]
    rw [this]
    refine (hY t).trans ?_
    constructor
    · rintro ⟨b, hb, k⟩; exact (tr_at h.b0 low (r.up hb ht)).mpr k
    · intro k
      obtain ⟨b, hb⟩ := F.upd a (ad (f+1+1)) t
      exact ⟨b, hb, (tr_at h.b0 low (r.up hb ht)).mp k⟩
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨m1, m2⟩ := (k2 ⟨t, k1 t ht⟩).mp ht
    exact ⟨⟨t, m1, rfl⟩, (key t (k1 t ht)).mp m2⟩
  · rintro ⟨⟨t, m1, rfl⟩, m2⟩
    have ht := (mem_e.mp m1).1
    exact ⟨t, (k2 ⟨t, ht⟩).mpr ⟨m1, (key t ht).mpr m2⟩, rfl⟩

open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
  StrictHomogeneity.CoherentTagged StrictHomogeneity.DefinableMaps
theorem mac_single : ∀ σ ∈ macL, σ.eval (Me (W := W)) Empty.elim Fin.elim0 := by
  intro σ h
  simp only [macL, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (eval_extensionality _).mpr fun _ _ h => ext h
  · exact (eval_emptySentence _).mpr ⟨_, emp⟩
  · exact eval_pairingSentence.mpr pairs
  · exact eval_unionSentence.mpr unions
  · exact (eval_powerSetSentence _).mpr powers
  · exact ExactZF.eval_infinitySentence.mpr infinity
  · exact eval_foundationSentence.mpr foundation
  · exact (eval_transitiveContainmentSentence _).mpr fun a => (in_R a).elim fun i h => ⟨R i, h, R_trans i⟩
  · exact (eval_rankSentence _).mpr fun a => (in_R a).elim fun i h => ⟨R i, stage i, h⟩

theorem tw_imp {F : N → Prop} {n a b} (h : Tw F n a) (k : Tw F n b) : Tw F (n+1) (Imp a b) := .inr (.inl ⟨a, b, rfl, h, k⟩)
theorem tw_all {F : N → Prop} {n a} (h : Tw F n a) : Tw F (n+1) (All a) := .inr (.inr ⟨a, rfl, h⟩)
theorem tw_spn {b : N} (h : B0 b) : Tw B0 11 (Spn b) := by
  have n0 : Tw B0 0 Bot := b_bot
  have neg : ∀ {n a}, Tw B0 n a → Tw B0 (n+1) (Neg a) := fun h => tw_imp h (tw_le (Nat.zero_le _) n0)
  have conj : ∀ {n a b}, Tw B0 n a → Tw B0 n b → Tw B0 (n+3) (Conj a b) := fun h k => neg (tw_imp (tw_mono _ 1 _ h) (neg k))
  have c := conj (n := 0) (b_at 0 (nm 2)) h
  have a : Tw B0 3 (At 2 0 (nm 1)) := tw_le (Nat.zero_le _) (n := 0) (b_at _ _)
  have i : Tw B0 7 (Iff' (At 2 0 (nm 1)) (Conj (At 2 0 (nm 2)) b)) := conj (tw_imp a c) (tw_imp c a)
  exact neg (tw_all (neg (tw_all i)))

/-- In the union of the levels every axiom of Mac is true, so Mac is consistent. -/
theorem con_mac : Con Fml0 AxMac := by
  have tc := fun {n} (φ : Fml Empty n) => tw_code (F := B0) b_bot b_eq b_at φ
  have big : ∀ l : List (Fml Empty 0), ∃ n, ∀ σ ∈ l, Tw B0 n (code σ) := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => by simp at h⟩
    | cons σ l ih =>
      obtain ⟨n, h⟩ := ih; obtain ⟨m, k⟩ := tc σ
      refine ⟨max m n, fun τ hτ => ?_⟩
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact tw_le (le_max_left _ _) k
      · exact tw_le (le_max_right _ _) (h τ hτ)
  obtain ⟨n, hn⟩ := big macL
  let m := max n 11
  obtain ⟨D, t, ag⟩ := truthTw cB0 (truth_b0 (W := W)) m
  have cm := cTw cB0 m
  refine consistent cFo cm (tw_low (fun _ => B0.fo) b_bot b_eq b_at m) dMac t fun a ha => ?_
  rcases axMac_iff.mp ha with ⟨σ, hσ, rfl⟩ | ⟨b, τ, rfl, h⟩
  · have k := tw_le (le_max_left n 11) (hn σ hσ)
    exact ⟨k, fun w => (t.sen cm σ k w).mpr (mac_single σ hσ)⟩
  · have k := tw_le (le_max_right n 11) (tw_spn h.b0)
    refine ⟨k, fun w => ?_⟩
    have k1 := cm.all (cm.imp k).1
    have k2 := (cm.imp k1).1
    have k3 := cm.all k2
    refine (t.exi cm k).mpr ?_
    obtain ⟨X, hX⟩ := sep h w
    refine ⟨X, (t.all _ _ k2).mpr fun x => ?_⟩
    have c1 := (cm.imp (cm.imp (cm.imp k3).1).1)
    rw [t.iff cm k3, t.mem _ _ _ c1.1, t.conj cm c1.2, t.mem _ _ _ (cm.imp (cm.imp c1.2).1).1, ag _ h.b0]
    rw [show nm (G := G) 2 = nm 1 + 1 from rfl, nm1, va_z, va_1, va_z, va_S, va_1]
    exact hX x
end PAProof.Up

namespace PAProof
variable [G : Gnd]
/-- In every model of PA: if NF is consistent, so is Mac. -/
theorem mac_of_nf (c : Con Fml0 AxNF) : Con Fml0 AxMac := by
  obtain ⟨K, cK, k0, E, D, t, h⟩ := complete cFo dNF (fun a ha => by
    rcases axNF_iff.mp ha with rfl | ⟨b, s, τ, rfl, st⟩
    · exact fo_code _
    · exact fo_ex (fo_all (fo_iff (fo_at _ _) st.fo))) c
  have H := nf_model t h
  obtain ⟨M, hM⟩ := BoffaF.Schema.basis_on H
  subst hM
  letI W : ExactMac.Typed.Gnd := ⟨⟨K, M, H.2⟩⟩
  letI : Cd ExactMac.Typed.U := cK
  haveI : Up.DE := ⟨t.dE cFo⟩
  exact Up.con_mac
end PAProof
