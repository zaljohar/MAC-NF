import PAProof.Rank
import PAProof.SixNF
import PAProof.Bounded

/-!
# Truth of bounded formulas in the union of the levels

For every level i and every bounded formula φ in the sense of N there is one
set of the model that decides φ on all assignments with values from level i.
-/

namespace PAProof.Up
open ExactMac PAProof ShortList
variable [G : PAProof.Gnd] [W : Typed.Gnd] [cU : Cd Typed.U] [dE : DE]

omit cU dE in
theorem fl : FinList Typed.E := ShortList.finList
theorem dEU : Dp fun p : U × U => Typed.E p.1 p.2 := dE.d
section
variable {X : Type} [Cd X] {f g h k : X → U}
@[pdf] theorem Dp.Pr' (a : Df f) (b : Df g) (c : Df h) : Dp fun x => Pr E (f x) (g x) (h x) :=
  (dPr fl dEU).comp3 a b c
@[pdf] theorem Dp.Val' (a : Df f) (b : Df g) (c : Df h) : Dp fun x => ShortList.Val E (f x) (g x) (h x) :=
  (dVal fl dEU).comp3 a b c
@[pdf] theorem Dp.Upd' (a : Df f) (b : Df g) (c : Df h) (d : Df k) : Dp fun x => Upd E (f x) (g x) (h x) (k x) :=
  Dp.comp (dUpd fl dEU) (a.pair (b.pair (c.pair d)))
end
omit cU dE in
theorem pr_kp (x y : U) : fl.pr x y = kp x y := by
  refine Typed.uext fun z => (fl.pr_spec x y z).trans (Iff.trans ?_ (Typed.up2_mem _ _ z).symm)
  refine or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · exact Typed.uext fun w => (h w).trans ((Typed.up2_mem x x w).trans or_self_iff).symm
  · rw [h]; exact fun w => (Typed.up2_mem x x w).trans or_self_iff
  · exact Typed.uext fun w => (h w).trans (Typed.up2_mem x y w).symm
  · rw [h]; exact fun w => Typed.up2_mem x y w

/-! ## Addresses -/
noncomputable def c0 : U := Classical.choose (fl (W := W)).empty
noncomputable def sg : U → N → U := Classical.choose (up_ex fl dEU)
theorem ups : Ups fl sg c0 := by
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (up_ex fl dEU)
  exact ⟨h1, h2, h3, Classical.choose_spec (fl (W := W)).empty⟩
/-- The address of a variable. -/
noncomputable def ad (i : N) : U := sg c0 i
@[pdf] theorem Df.ad' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => ad (f x) := by
  have := ups.d; unfold ad; pdf
theorem ad_inj {i j : N} (h : ad i = ad j) : i = j := ups.cinj fl h
@[pdf] theorem Df.sb' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) : Df fun x => sb (f x) (g x) :=
  Df.sb0.comp2 h k

/-! ## The deciding sets -/
noncomputable def vat (s n : N) : U := at0 c0 (get s n)
@[pdf] theorem Df.vat' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) : Df fun x => vat (f x) (g x) := by
  have := Df.at0 (c0 (W := W)); unfold vat; pdf
/-- One step of the recursion. n codes a formula with a context length. -/
def Loc (i n s : N) (v : U) : Prop :=
  (∀ l, n = pr Bot l → ∀ a, ¬ E a v) ∧
  (∀ x y l, n = pr (At 1 x y) l → ∀ a, E a v ↔
    ∃ t, ShortList.Val E a (ad (sb l (x+1))) t ∧ ShortList.Val E a (ad (sb l (y+1))) t) ∧
  (∀ x y l, n = pr (At 2 x y) l → ∀ a, E a v ↔ ∃ t u p, ShortList.Val E a (ad (sb l (x+1))) t ∧
    ShortList.Val E a (ad (sb l (y+1))) u ∧ Pr E p t u ∧ E p (Q i)) ∧
  (∀ f g l, n = pr (Imp f g) l → ∀ a, E a v ↔ (E a (vat s (pr f l)) → E a (vat s (pr g l)))) ∧
  (∀ y f l, n = pr (All (Imp (At 2 0 (y+1)) f)) l → ∀ a, E a v ↔ ∀ t, E t (A i) → ∀ b, Upd E b a (ad l) t →
    (∃ t' u p, ShortList.Val E b (ad l) t' ∧ ShortList.Val E b (ad (sb l (y+1))) u ∧ Pr E p t' u ∧ E p (Q i)) →
      E b (vat s (pr f (l+1))))
theorem dLoc : Dp fun p : (N × N × N) × U => Loc p.1.1 p.1.2.1 p.1.2.2 p.2 := by unfold Loc; pdf
theorem loc_ex (i n s : N) : ∃ v, Loc i n s v := by
  have F := fl (W := W)
  have no : ∀ {j k : ℕ} {x y l m : N}, j ≠ k → n = pr (tg j x) l → n = pr (tg k y) m → ∀ {P : Prop}, P :=
    fun h e e' => (tgn h (pr_inj (e.symm.trans e')).1).elim
  have ii : ∀ {j : ℕ} {x y l m : N}, n = pr (tg j x) l → n = pr (tg j y) m → x = y ∧ l = m :=
    fun e e' => ⟨(tg_inj.mp (pr_inj (e.symm.trans e')).1).2, (pr_inj (e.symm.trans e')).2⟩
  by_cases h1 : ∃ x y l, n = pr (At 1 x y) l
  · obtain ⟨x, y, l, e⟩ := h1
    obtain ⟨v, hv⟩ := F.equal (ad (sb l (x+1))) (ad (sb l (y+1)))
    refine ⟨v, fun l' e' => no (by decide) e e', fun x' y' l' e' => ?_, fun x' y' l' e' => no (by decide) e e',
      fun f g l' e' => no (by decide) e e', fun y' f l' e' => no (by decide) e e'⟩
    obtain ⟨e1, rfl⟩ := ii e e'; obtain ⟨rfl, rfl⟩ := pr_inj e1; exact hv
  by_cases h2 : ∃ x y l, n = pr (At 2 x y) l
  · obtain ⟨x, y, l, e⟩ := h2
    obtain ⟨v, hv⟩ := F.member (Q i) (ad (sb l (x+1))) (ad (sb l (y+1)))
    refine ⟨v, fun l' e' => no (by decide) e e', fun x' y' l' e' => no (by decide) e e', fun x' y' l' e' => ?_,
      fun f g l' e' => no (by decide) e e', fun y' f l' e' => no (by decide) e e'⟩
    obtain ⟨e1, rfl⟩ := ii e e'; obtain ⟨rfl, rfl⟩ := pr_inj e1; exact hv
  by_cases h3 : ∃ x y l, n = pr (Imp x y) l
  · obtain ⟨x, y, l, e⟩ := h3
    obtain ⟨v, hv⟩ := F.imp (vat s (pr x l)) (vat s (pr y l))
    refine ⟨v, fun l' e' => no (by decide) e e', fun x' y' l' e' => no (by decide) e e',
      fun f g l' e' => no (by decide) e e', fun x' y' l' e' => ?_, fun y' f l' e' => no (by decide) e e'⟩
    obtain ⟨e1, rfl⟩ := ii e e'; obtain ⟨rfl, rfl⟩ := pr_inj e1; exact hv
  by_cases h4 : ∃ y f l, n = pr (All (Imp (At 2 0 (y+1)) f)) l
  · obtain ⟨y, f, l, e⟩ := h4
    obtain ⟨m, hm⟩ := F.member (Q i) (ad l) (ad (sb l (y+1)))
    obtain ⟨r, hr⟩ := F.imp m (vat s (pr f (l+1)))
    obtain ⟨v, hv⟩ := F.every (A i) r (ad l)
    refine ⟨v, fun l' e' => no (by decide) e e', fun x' y' l' e' => no (by decide) e e',
      fun f g l' e' => no (by decide) e e', fun x' y' l' e' => no (by decide) e e', fun y' f' l' e' => ?_⟩
    obtain ⟨e1, rfl⟩ := ii e e'
    obtain ⟨e2, rfl⟩ := Imp_inj e1
    obtain rfl := add_right_cancel (pr_inj (tg_inj.mp e2).2).2
    exact fun a => (hv a).trans (forall_congr' fun t => imp_congr_right fun _ => forall_congr' fun b =>
      imp_congr_right fun _ => (hr b).trans (imp_congr (hm b) Iff.rfl))
  · exact ⟨c0, fun _ _ => ups.e, fun x y l e => (h1 ⟨x, y, l, e⟩).elim, fun x y l e => (h2 ⟨x, y, l, e⟩).elim,
      fun x y l e => (h3 ⟨x, y, l, e⟩).elim, fun x y l e => (h4 ⟨x, y, l, e⟩).elim⟩

theorem ss_ex : ∃ F : N → N → N, (Df fun p : N × N => F p.1 p.2) ∧
    ∀ i n, ∃ s v, (∀ k < n, get s k = F i k) ∧ F i n = cd v ∧ Loc i n s v := by
  obtain ⟨f, df, hf⟩ := skolem (R := fun (p : N × N × N) v => Loc p.1 p.2.1 p.2.2 v) dLoc fun p => loc_ex _ _ _
  obtain ⟨F, dF, h⟩ := wrec_ex (X := N) (H := fun i n s => cd (f (i, n, s))) (by pdf)
  refine ⟨F, dF, fun i n => ?_⟩
  obtain ⟨s, h1, h2⟩ := h i n
  exact ⟨s, _, h1, h2, hf (i, n, s)⟩
/-- The set deciding φ at level i, with context length l. -/
noncomputable def ss (i f l : N) : U := at0 c0 (Classical.choose ss_ex i (pr f l))
@[pdf] theorem Df.ss' {X : Type} [Cd X] {f g h : X → N} (a : Df f) (b : Df g) (c : Df h) :
    Df fun x => ss (f x) (g x) (h x) := by
  have := Df.at0 (c0 (W := W)); have := (Classical.choose_spec ss_ex).1; unfold ss; pdf
theorem pr_lt {x y x' y' : N} (h : x < x') (k : x + y ≤ x' + y') : pr x y < pr x' y' := by
  unfold pr
  exact add_lt_add_left (add_lt_add_of_le_of_lt (mul_le_mul k k (zero_le' _) (zero_le' _)) h) 1
theorem ss_loc (i f l : N) : ∃ s, (∀ f' l', pr f' l' < pr f l → vat s (pr f' l') = ss i f' l') ∧ Loc i (pr f l) s (ss i f l) := by
  obtain ⟨s, v, h1, h2, h3⟩ := (Classical.choose_spec ss_ex).2 i (pr f l)
  refine ⟨s, fun f' l' h => by unfold vat ss; rw [h1 _ h], ?_⟩
  have : ss i f l = v := by unfold ss; rw [h2, at0_el]
  rw [this]; exact h3
theorem ss_bot (i l : N) (a : U) : ¬ E a (ss i Bot l) := by
  obtain ⟨s, _, h⟩ := ss_loc i Bot l; exact h.1 l rfl a
theorem ss_eq (i x y l : N) (a : U) : E a (ss i (At 1 x y) l) ↔
    ∃ t, ShortList.Val E a (ad (sb l (x+1))) t ∧ ShortList.Val E a (ad (sb l (y+1))) t := by
  obtain ⟨s, _, h⟩ := ss_loc i (At 1 x y) l; exact h.2.1 x y l rfl a
theorem ss_mem (i x y l : N) (a : U) : E a (ss i (At 2 x y) l) ↔ ∃ t u p, ShortList.Val E a (ad (sb l (x+1))) t ∧
    ShortList.Val E a (ad (sb l (y+1))) u ∧ Pr E p t u ∧ E p (Q i) := by
  obtain ⟨s, _, h⟩ := ss_loc i (At 2 x y) l; exact h.2.2.1 x y l rfl a
theorem ss_imp (i f g l : N) (a : U) : E a (ss i (Imp f g) l) ↔ (E a (ss i f l) → E a (ss i g l)) := by
  obtain ⟨s, k, h⟩ := ss_loc i (Imp f g) l
  rw [← k f l (pr_lt (lt_Imp1 _ _) (add_le_add_left (lt_Imp1 _ _).le _)), ← k g l (pr_lt (lt_Imp2 _ _) (add_le_add_left (lt_Imp2 _ _).le _))]
  exact h.2.2.2.1 f g l rfl a
theorem ss_all (i y f l : N) (a : U) : E a (ss i (All (Imp (At 2 0 (y+1)) f)) l) ↔
    ∀ t, E t (A i) → ∀ b, Upd E b a (ad l) t →
      (∃ t' u p, ShortList.Val E b (ad l) t' ∧ ShortList.Val E b (ad (sb l (y+1))) u ∧ Pr E p t' u ∧ E p (Q i)) →
        E b (ss i f (l+1)) := by
  obtain ⟨s, k, h⟩ := ss_loc i (All (Imp (At 2 0 (y+1)) f)) l
  have q : f < All (Imp (At 2 0 (y+1)) f) := (lt_Imp2 _ _).trans (lt_All _)
  rw [← k f (l+1) (pr_lt q (by
    rw [show f + (l+1) = f + 1 + l by ring]; exact add_le_add_left (lt_iff.mp q) l))]
  exact h.2.2.2.2 y f l rfl a
end PAProof.Up
