import PAProof.Calc

/-! # Truth in a definable structure, and soundness -/

namespace PAProof
variable [G : Gnd]

section
variable {K : Type} [Cd K] (k0 : K)
/-- The code of an element. It is never 0. -/
def cd (a : K) : N := Cd.el a + 1
omit k0 in
theorem cd_inj {a b : K} (h : cd a = cd b) : a = b := Cd.inj (add_right_cancel h)
omit k0 in
@[pdf] theorem Df.cd' {X : Type} [Cd X] {f : X → K} (h : Df f) : Df fun x => cd (f x) := by
  have := Df.el (A := K); unfold cd; pdf
/-- The element of K with code c, or k0. -/
noncomputable def at0 (c : N) : K := by
  classical exact if h : ∃ a : K, cd a = c then Classical.choose h else k0
@[simp] theorem at0_el (a : K) : at0 k0 (cd a) = a := by
  have h : ∃ b : K, cd b = cd a := ⟨a, rfl⟩
  unfold at0; rw [dif_pos h]; exact cd_inj (Classical.choose_spec h)
theorem at0_not {c : N} (h : ¬ ∃ a : K, cd a = c) : at0 k0 c = k0 := by unfold at0; rw [dif_neg h]
@[simp] theorem at0_z : at0 k0 0 = k0 := at0_not k0 fun ⟨a, h⟩ => S_ne _ (by rw [S_eq]; exact h)
theorem Df.at0 : Df (PAProof.at0 k0) := by
  refine Df.of_graph (R := fun c a => cd a = c ∨ ((¬ ∃ b : K, cd b = c) ∧ a = k0))
    (by pdf) fun c a => ?_
  by_cases h : ∃ b : K, cd b = c
  · obtain ⟨b, rfl⟩ := h
    rw [at0_el]
    exact ⟨fun e => .inl (congrArg _ e.symm), fun k => k.elim (fun e => (cd_inj e).symm) fun k => (k.1 ⟨b, rfl⟩).elim⟩
  · rw [at0_not k0 h]
    exact ⟨fun e => .inr ⟨h, e.symm⟩, fun k => k.elim (fun e => (h ⟨a, e⟩).elim) fun k => k.2.symm⟩
/-- The value of variable i under the list w. -/
noncomputable def va (w i : N) : K := at0 k0 (look w i)
theorem Df.va0 : Df fun p : N × N => va k0 p.1 p.2 := (Df.at0 k0).comp (by pdf)
@[simp] theorem va_nil (i : N) : va k0 0 i = k0 := by simp [va]
@[simp] theorem va_z (a : K) (w : N) : va k0 (pr (cd a) w) 0 = a := by simp [va, at0_el]
@[simp] theorem va_S (x w i : N) : va k0 (pr x w) (i+1) = va k0 w i := by simp [va]
@[simp] theorem va_1 (x w : N) : va k0 (pr x w) 1 = va k0 w 0 := by rw [← va_S k0 x w 0, zero_add]
/-- Every definable assignment on the entries of a list is given by a list. -/
theorem env_ex {f : N → K} (hf : Df f) (h0 : f 0 = k0) (e : N) : ∃ w, Ls w ∧ ∀ i, va k0 w i = f (look e i) := by
  have dv := Df.va0 k0
  refine lind (P := fun e => ∃ w, Ls w ∧ ∀ i, va k0 w i = f (look e i)) (by pdf) ?_ ?_ e
  · exact fun z hz => ⟨0, ls_nil, fun i => by rw [look_not hz, h0, va_nil]⟩
  · rintro x l ⟨w, h1, h2⟩
    refine ⟨pr (cd (f x)) w, ls_cons.mpr h1, fun i => ?_⟩
    rcases cases i with rfl | ⟨i, rfl⟩
    · simp
    · simp [h2]
end

/-- A class of formulas, closed under direct subformulas. -/
structure Cls (F : N → Prop) : Prop where
  d : Dp F
  at1 : F (At 1 0 (nm 1))
  at2 : F (At 2 0 (nm 1))
  cs : ∀ a, F a → a = Bot ∨ (∃ i j, a = At 1 i j) ∨ (∃ i j, a = At 2 i j) ∨
    (∃ b c, a = Imp b c ∧ F b ∧ F c) ∨ ∃ b, a = All b ∧ F b

theorem Imp_inj {a b c d : N} (h : Imp a b = Imp c d) : a = c ∧ b = d := pr_inj (tg_inj.mp h).2
theorem All_inj {a b : N} (h : All a = All b) : a = b := (tg_inj.mp h).2
theorem yes_inj {a e a' e' : N} (h : yes a e = yes a' e') : a = a' ∧ e = e' := pr_inj (pr_inj h).1
theorem no_inj {a e a' e' : N} (h : no a e = no a' e') : a = a' ∧ e = e' := pr_inj (pr_inj h).1
theorem yes_no {a e a' e' : N} : yes a e ≠ no a' e' := fun h =>
  absurd (nm_inj (i := 1) (j := 0) (pr_inj h).2) (by decide)
theorem tgn {i j : ℕ} {x y : N} (h : i ≠ j) : tg i x ≠ tg j y := fun k => h (tg_inj.mp k).1
section
variable {F : N → Prop} (hF : Cls F)
include hF
theorem Cls.imp {a b : N} (h : F (Imp a b)) : F a ∧ F b := by
  rcases hF.cs _ h with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ | ⟨c, d, e, k⟩ | ⟨c, e, _⟩
  · exact (tgn (by decide) e).elim
  · exact (tgn (by decide) e).elim
  · exact (tgn (by decide) e).elim
  · obtain ⟨rfl, rfl⟩ := Imp_inj e; exact k
  · exact (tgn (by decide) e).elim
theorem Cls.all {a : N} (h : F (All a)) : F a := by
  rcases hF.cs _ h with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ | ⟨c, d, e, k⟩ | ⟨c, e, k⟩
  · exact (tgn (by decide) e).elim
  · exact (tgn (by decide) e).elim
  · exact (tgn (by decide) e).elim
  · exact (tgn (by decide) e).elim
  · rw [All_inj e]; exact k
end
theorem lt_tg (k : ℕ) (x : N) : x < tg k x := lt_pr_right _ _
theorem lt_Imp1 (a b : N) : a < Imp a b := (lt_pr_left a b).trans (lt_tg _ _)
theorem lt_Imp2 (a b : N) : b < Imp a b := (lt_pr_right a b).trans (lt_tg _ _)
theorem lt_All (a : N) : a < All a := lt_tg _ _

/-- D is a truth definition for the formulas in F, in the structure (K, E). -/
structure Truth (F : N → Prop) {K : Type} [Cd K] (k0 : K) (E : K → K → Prop) (D : N → N → Prop) : Prop where
  d : Dp fun p : N × N => D p.1 p.2
  bot : ∀ w, ¬ D Bot w
  eq : ∀ i j w, F (At 1 i j) → (D (At 1 i j) w ↔ va k0 w i = va k0 w j)
  mem : ∀ i j w, F (At 2 i j) → (D (At 2 i j) w ↔ E (va k0 w i) (va k0 w j))
  imp : ∀ a b w, F (Imp a b) → (D (Imp a b) w ↔ (D a w → D b w))
  all : ∀ a w, F (All a) → (D (All a) w ↔ ∀ x : K, D a (pr (cd x) w))

section
variable {F T : N → Prop} {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop}
theorem Truth.ext (h : Truth F k0 E D) (hF : Cls F) {a : N} (ha : F a) {w w' : N}
    (e : ∀ i, va k0 w i = va k0 w' i) : D a w ↔ D a w' := by
  have dD := h.d; have dF := hF.d; have dv := Df.va0 k0
  refine sind (P := fun a => F a → ∀ w w', (∀ i, va k0 w i = va k0 w' i) → (D a w ↔ D a w'))
    (by pdf) ?_ a ha w w' e
  intro a ih ha w w' e
  rcases hF.cs a ha with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨c, d, rfl, k1, k2⟩ | ⟨c, rfl, k⟩
  · exact iff_of_false (h.bot w) (h.bot w')
  · rw [h.eq _ _ _ ha, h.eq _ _ _ ha, e, e]
  · rw [h.mem _ _ _ ha, h.mem _ _ _ ha, e, e]
  · rw [h.imp _ _ _ ha, h.imp _ _ _ ha, ih c (lt_Imp1 _ _) k1 w w' e, ih d (lt_Imp2 _ _) k2 w w' e]
  · rw [h.all _ _ ha, h.all _ _ ha]
    refine forall_congr' fun x => ih c (lt_All _) k _ _ fun i => ?_
    rcases cases i with rfl | ⟨i, rfl⟩
    · simp
    · simp [e]

/-- A theory with a definable model and a truth definition is consistent. -/
theorem sound (hF : Cls F) (h : Truth F k0 E D) (dT : Dp T) (hT : ∀ a, T a → F a ∧ ∀ w, D a w) : Con F T := by
  have dD := h.d; have dF := hF.d; have dv := Df.va0 k0; have da := Df.at0 k0
  let I : N → N → K := fun s p => at0 k0 (get s p)
  let Rel : N → N → N → Prop := fun s e w => ∀ i, va k0 w i = I s (look e i)
  let ok : N → N → Prop := fun s x => (∀ a e, x = yes a e → F a ∧ ∀ w, Rel s e w → D a w) ∧
    ∀ a e, x = no a e → F a ∧ ∀ w, Rel s e w → ¬ D a w
  let P : N → Prop := fun g => ∀ s, I s 0 = k0 → (∀ x, Mem x g → ok s x) → False
  have dP : Dp P := by dsimp only [P, ok, Rel, I]; pdf
  have ex : ∀ s, I s 0 = k0 → ∀ e, ∃ w, Rel s e w := fun s s0 e => by
    obtain ⟨w, _, h⟩ := env_ex k0 (f := I s) (by dsimp only [I]; pdf) s0 e; exact ⟨w, h⟩
  have add : ∀ {s x g}, (∀ x, Mem x g → ok s x) → ok s x → ∀ y, Mem y (pr x g) → ok s y := by
    intro s x g h k y hy
    rcases (mem_cons _ _ _).mp hy with rfl | hy
    · exact k
    · exact h y hy
  have okY : ∀ {s a e}, F a → (∀ w, Rel s e w → D a w) → ok s (yes a e) := fun hf hw =>
    ⟨fun _ _ k => by obtain ⟨rfl, rfl⟩ := yes_inj k; exact ⟨hf, hw⟩, fun _ _ k => (yes_no k).elim⟩
  have okN : ∀ {s a e}, F a → (∀ w, Rel s e w → ¬ D a w) → ok s (no a e) := fun hf hw =>
    ⟨fun _ _ k => (yes_no k.symm).elim, fun _ _ k => by obtain ⟨rfl, rfl⟩ := no_inj k; exact ⟨hf, hw⟩⟩
  have one : ∀ {s a e w}, F a → Rel s e w → D a w → ∀ w', Rel s e w' → D a w' := fun hf r k w' r' =>
    (h.ext hF hf fun i => (r i).trans (r' i).symm).mp k
  have cr : ∀ {s c w}, Rel s c w → ∀ i, va k0 w i = I s (look c i) := fun h => h
  have tw : ∀ {s c d w}, Rel s (two c d) w → va k0 w 0 = I s c ∧ va k0 w (nm 1) = I s d := by
    intro s c d w r
    exact ⟨by rw [r, two, look_z], by rw [r, nm1, two, look_1]⟩
  suffices h0 : ∀ g, Ref F T g → P g by
    intro r
    obtain ⟨s, hs⟩ := code_ex (f := fun _ => cd k0) (.const _) 1
    exact h0 0 r s (by simp only [I]; rw [hs 0 (lt_iff.mpr (by rw [zero_add])), at0_el]) fun x hx => (mem_nil x hx).elim
  intro g r
  refine Ref.ind dF dT dP ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ r
  · intro g e m s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    exact h.bot w (((k _ m).1 _ _ rfl).2 w hw)
  · intro g a e m m' s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    exact ((k _ m').2 _ _ rfl).2 w hw (((k _ m).1 _ _ rfl).2 w hw)
  · intro g a e ha h1 h2 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    by_cases c : D a w
    · exact h1 s s0 (add k (okY ha (one ha hw c)))
    · exact h2 s s0 (add k (okN ha fun w' r' k' => c (one ha r' k' w hw)))
  · intro g a b e m h1 h2 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    obtain ⟨f, t⟩ := (k _ m).1 _ _ rfl
    obtain ⟨fa, fb⟩ := hF.imp f
    by_cases c : D a w
    · exact h2 s s0 (add k (okY fb (one fb hw ((h.imp _ _ _ f).mp (t w hw) c))))
    · exact h1 s s0 (add k (okN fa fun w' r' k' => c (one fa r' k' w hw)))
  · intro g a b e m h1 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    obtain ⟨f, t⟩ := (k _ m).2 _ _ rfl
    obtain ⟨fa, fb⟩ := hF.imp f
    have := t w hw
    rw [h.imp _ _ _ f] at this
    push_neg at this
    exact h1 s s0 (add (add k (okN fb fun w' r' k' => this.2 (one fb r' k' w hw))) (okY fa (one fa hw this.1)))
  · intro g a e c m h1 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    obtain ⟨f, t⟩ := (k _ m).1 _ _ rfl
    refine h1 s s0 (add k (okY (hF.all f) (one (w := pr (cd (I s c)) w) (hF.all f) ?_ ((h.all _ _ f).mp (t w hw) _))))
    intro i
    rcases cases i with rfl | ⟨i, rfl⟩
    · simp
    · rw [va_S, look_S]; exact hw i
  · intro g a e c m hc h1 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 e
    obtain ⟨f, t⟩ := (k _ m).2 _ _ rfl
    have := t w hw
    rw [h.all _ _ f] at this
    push_neg at this
    obtain ⟨x, hx⟩ := this
    have lo : ∀ p < c, I (ext s c (cd x)) p = I s p := fun p hp => by simp only [I]; rw [ext_lt hp]
    have top : I (ext s c (cd x)) c = x := by simp only [I]; rw [ext_top, at0_el]
    have es : ∀ a e σ, Mem (pr (pr a e) σ) g → ∀ i, look e i < c := fun a e σ m i =>
      (look_le e i).trans_lt ((lt_pr_right a e).trans ((lt_pr_left _ _).trans ((mem_lt m).trans hc)))
    refine h1 (ext s c (cd x)) (by rw [lo 0 (lt_of_le_of_lt (zero_le' g) hc), s0]) (add (fun y hy => ?_) ?_)
    · obtain ⟨k1, k2⟩ := k y hy
      refine ⟨fun a e he => ⟨(k1 a e he).1, fun w hw => (k1 a e he).2 w fun i => ?_⟩,
        fun a e he => ⟨(k2 a e he).1, fun w hw => (k2 a e he).2 w fun i => ?_⟩⟩
      · subst he; rw [hw i, lo _ (es _ _ _ hy i)]
      · subst he; rw [hw i, lo _ (es _ _ _ hy i)]
    · refine okN (hF.all f) fun w' r' k' => hx ((h.ext hF (hF.all f) fun i => ?_).mp k')
      rw [r' i]
      rcases cases i with rfl | ⟨i, rfl⟩
      · simp [top]
      · rw [va_S, look_S, lo _ (es _ _ _ m i), hw i]
  · rintro g i j e _ (rfl | rfl) _ _ m h1 s s0 k <;> obtain ⟨f, t⟩ := (k _ m).1 _ _ rfl <;> obtain ⟨w, hw⟩ := ex s s0 e
    · refine h1 s s0 (add k (okY hF.at1 fun w' r' => ?_))
      rw [h.eq _ _ _ hF.at1, (tw r').1, (tw r').2, ← hw, ← hw]; exact (h.eq _ _ _ f).mp (t w hw)
    · refine h1 s s0 (add k (okY hF.at2 fun w' r' => ?_))
      rw [h.mem _ _ _ hF.at2, (tw r').1, (tw r').2, ← hw, ← hw]; exact (h.mem _ _ _ f).mp (t w hw)
  · rintro g i j e _ (rfl | rfl) _ _ m h1 s s0 k <;> obtain ⟨f, t⟩ := (k _ m).2 _ _ rfl <;> obtain ⟨w, hw⟩ := ex s s0 e
    · refine h1 s s0 (add k (okN hF.at1 fun w' r' => ?_))
      rw [h.eq _ _ _ hF.at1, (tw r').1, (tw r').2, ← hw, ← hw]; exact (h.eq _ _ _ f).not.mp (t w hw)
    · refine h1 s s0 (add k (okN hF.at2 fun w' r' => ?_))
      rw [h.mem _ _ _ hF.at2, (tw r').1, (tw r').2, ← hw, ← hw]; exact (h.mem _ _ _ f).not.mp (t w hw)
  · intro g c h1 s s0 k
    refine h1 s s0 (add k (okY hF.at1 fun w' r' => ?_))
    rw [h.eq _ _ _ hF.at1, (tw r').1, (tw r').2]
  · intro g c d d' m m' h1 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 (two c d)
    obtain ⟨w', hw'⟩ := ex s s0 (two c d')
    have a1 := (h.eq _ _ _ hF.at1).mp (((k _ m).1 _ _ rfl).2 w hw)
    have a2 := (h.eq _ _ _ hF.at1).mp (((k _ m').1 _ _ rfl).2 w' hw')
    rw [(tw hw).1, (tw hw).2] at a1; rw [(tw hw').1, (tw hw').2] at a2
    refine h1 s s0 (add k (okY hF.at1 fun w' r' => ?_))
    rw [h.eq _ _ _ hF.at1, (tw r').1, (tw r').2, ← a1, ← a2]
  · intro g c d c' d' m m' m2 h1 s s0 k
    obtain ⟨w, hw⟩ := ex s s0 (two c d)
    obtain ⟨w', hw'⟩ := ex s s0 (two c' d')
    obtain ⟨w2, hw2⟩ := ex s s0 (two c c')
    have a1 := (h.eq _ _ _ hF.at1).mp (((k _ m).1 _ _ rfl).2 w hw)
    have a2 := (h.eq _ _ _ hF.at1).mp (((k _ m').1 _ _ rfl).2 w' hw')
    have a3 := (h.mem _ _ _ hF.at2).mp (((k _ m2).1 _ _ rfl).2 w2 hw2)
    rw [(tw hw).1, (tw hw).2] at a1; rw [(tw hw').1, (tw hw').2] at a2
    rw [(tw hw2).1, (tw hw2).2] at a3
    refine h1 s s0 (add k (okY hF.at2 fun w' r' => ?_))
    rw [h.mem _ _ _ hF.at2, (tw r').1, (tw r').2, ← a1, ← a2]; exact a3
  · intro g a e ha h1 s s0 k
    exact h1 s s0 (add k (okY (hT a ha).1 fun w _ => (hT a ha).2 w))
end
end PAProof
