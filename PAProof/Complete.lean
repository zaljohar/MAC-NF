import PAProof.Truth

/-! # A consistent theory has a definable model with a truth definition -/

namespace PAProof
variable [G : Gnd]
attribute [local irreducible] pr

/-- One step: decide the node k, and add a witness. -/
noncomputable def nextB (F T : N → Prop) (k g : N) : N := by
  classical exact (
      if F (hd k) ∧ k = pr (hd k) (tl k) then
        if Ref F T (pr (yes (hd k) (tl k)) g) then
          if hd k = All (tl (hd k)) then
            pr (no (tl (hd k)) (pr (pr (no (hd k) (tl k)) g + 1) (tl k))) (pr (no (hd k) (tl k)) g)
          else pr (no (hd k) (tl k)) g
        else pr (yes (hd k) (tl k)) g
      else g)

variable {F T : N → Prop} (hF : Cls F) (dT : Dp T)
include hF dT
theorem d_next : Df fun p : N × N × N => nextB F T p.2.1 p.2.2 := by
  classical
  have dF := hF.d; have dR := dRef dF dT
  unfold nextB
  pdf

omit hF dT in
theorem next_no {k g a e : N} (ha : F a) (e1 : k = pr a e) (r : Ref F T (pr (yes a e) g)) :
    Mem (no a e) (nextB F T k g) ∧ (∀ x, Mem x g → Mem x (nextB F T k g)) ∧
      ∀ b, a = All b → ∃ c, Mem (no b (pr c e)) (nextB F T k g) := by
  subst e1
  unfold nextB
  simp only [hd_pr, tl_pr, ha, r, and_self, if_true]
  split_ifs with c
  · refine ⟨by simp, fun x hx => by simp [hx], ?_⟩
    rintro b rfl
    refine ⟨pr (no (All b) e) g + 1, ?_⟩
    rw [show tl (All b) = b by rw [All, tg, tl_pr]]; simp
  · refine ⟨by simp, fun x hx => by simp [hx], ?_⟩
    rintro b rfl
    exact (c (by rw [show tl (All b) = b by rw [All, tg, tl_pr]])).elim
omit hF dT in
theorem next_yes {k g a e : N} (ha : F a) (e1 : k = pr a e) (r : ¬ Ref F T (pr (yes a e) g)) :
    nextB F T k g = pr (yes a e) g := by
  subst e1; unfold nextB; simp only [hd_pr, tl_pr, ha, r, and_self, if_true, if_false]
omit hF dT in
theorem next_not {k g : N} (h : ¬ ∃ a e, F a ∧ k = pr a e) : nextB F T k g = g := by
  unfold nextB; rw [if_neg fun c => h ⟨_, _, c⟩]
theorem next_con {k g : N} (h : ¬ Ref F T g) : ¬ Ref F T (nextB F T k g) := by
  by_cases c : ∃ a e, F a ∧ k = pr a e
  · obtain ⟨a, e, ha, rfl⟩ := c
    by_cases r : Ref F T (pr (yes a e) g)
    · have r1 : ¬ Ref F T (pr (no a e) g) := fun k => h (Ref.cut ha r k)
      unfold nextB
      simp only [hd_pr, tl_pr, ha, r, and_self, if_true]
      split_ifs with c
      · intro k
        refine r1 (Ref.allN (a := tl a) (e := e) hF.d dT ?_ (lt_succ.mpr le_rfl) k)
        rw [← c]; simp
      · exact r1
    · rw [next_yes ha rfl r]; exact r
  · rw [next_not c]; exact h

theorem branch_ex (c : Con F T) : ∃ B : N → N, Df B ∧ (∀ k, ¬ Ref F T (B k)) ∧
    ∀ k, B (k+1) = nextB F T k (B k) := by
  have dn := d_next hF dT
  obtain ⟨B, d, h0, h1⟩ := rec_ex (X := N) (A := N) (a0 := fun _ => 0) (h := fun _ k g => nextB F T k g)
    (.const _) dn
  have dB := Df.sep d 0
  have dF := hF.d; have dR := dRef dF dT
  refine ⟨B 0, dB, ind (P := fun k => ¬ Ref F T (B 0 k)) (by pdf) (by rw [h0]; exact c) fun n k => ?_, h1 0⟩
  rw [h1]; exact next_con hF dT k

/-- A complete branch: V a e says that a with parameters e is true. -/
structure Branch (F T : N → Prop) (V : N → N → Prop) : Prop where
  d : Dp fun p : N × N => V p.1 p.2
  bot : ∀ e, ¬ V Bot e
  imp : ∀ {a b e}, F (Imp a b) → (V (Imp a b) e ↔ (V a e → V b e))
  all : ∀ {a e}, F (All a) → (V (All a) e ↔ ∀ c, V a (pr c e))
  eq : ∀ {i j e}, F (At 1 i j) → Ls e → (V (At 1 i j) e ↔ V (At 1 0 (nm 1)) (two (look e i) (look e j)))
  mem : ∀ {i j e}, F (At 2 i j) → Ls e → (V (At 2 i j) e ↔ V (At 2 0 (nm 1)) (two (look e i) (look e j)))
  refl : ∀ c, V (At 1 0 (nm 1)) (two c c)
  euc : ∀ {c d d'}, V (At 1 0 (nm 1)) (two c d) → V (At 1 0 (nm 1)) (two c d') → V (At 1 0 (nm 1)) (two d d')
  cong : ∀ {c d c' d'}, V (At 1 0 (nm 1)) (two c d) → V (At 1 0 (nm 1)) (two c' d') →
    V (At 2 0 (nm 1)) (two c c') → V (At 2 0 (nm 1)) (two d d')
  ax : ∀ {a e}, T a → V a e

theorem full_branch (hT : ∀ a, T a → F a) (con : Con F T) : ∃ V, Branch F T V := by
  have dF := hF.d
  obtain ⟨B, dB, hB, BS⟩ := branch_ex hF dT con
  have mono1 : ∀ k x, Mem x (B k) → Mem x (B (k+1)) := by
    intro k x hx
    rw [BS]
    by_cases c : ∃ a e, F a ∧ k = pr a e
    · obtain ⟨a, e, ha, hk⟩ := c
      by_cases r : Ref F T (pr (yes a e) (B k))
      · exact (next_no ha hk r).2.1 x hx
      · rw [next_yes ha hk r]; simp [hx]
    · rw [next_not c]; exact hx
  have mono : ∀ {k l x}, k ≤ l → Mem x (B k) → Mem x (B l) := by
    rintro k _ x ⟨d, rfl⟩ hx
    refine ind (P := fun d => Mem x (B (k + d))) (by pdf) (by rwa [add_zero]) (fun d h => ?_) d
    rw [← add_assoc]; exact mono1 _ _ h
  let V : N → N → Prop := fun a e => ∃ k, Mem (yes a e) (B k)
  let W : N → N → Prop := fun a e => ∃ k, Mem (no a e) (B k)
  have dV : Dp fun p : N × N => V p.1 p.2 := by dsimp only [V]; pdf
  have dW : Dp fun p : N × N => W p.1 p.2 := by dsimp only [W]; pdf
  have dec : ∀ {a e}, F a → V a e ∨ W a e := by
    intro a e ha
    by_cases r : Ref F T (pr (yes a e) (B (pr a e)))
    · exact .inr ⟨_, by rw [BS]; exact (next_no ha rfl r).1⟩
    · exact .inl ⟨pr a e + 1, by rw [BS, next_yes ha rfl r]; simp⟩
  have no2 : ∀ {a e}, V a e → W a e → False := by
    rintro a e ⟨k, h⟩ ⟨l, h'⟩
    exact hB (max k l) (Ref.close dF dT (mono (le_max_left _ _) h) (mono (le_max_right _ _) h'))
  have nW : ∀ {a e}, F a → ¬ V a e → W a e := fun h k => (dec h).resolve_left k
  have clY : ∀ {a e g}, Mem (no a e) g → Ref F T (pr (yes a e) g) := fun h =>
    Ref.close dF dT ((mem_cons _ _ _).mpr (.inl rfl)) ((mem_cons _ _ _).mpr (.inr h))
  have clN : ∀ {a e g}, Mem (yes a e) g → Ref F T (pr (no a e) g) := fun h =>
    Ref.close dF dT ((mem_cons _ _ _).mpr (.inr h)) ((mem_cons _ _ _).mpr (.inl rfl))
  have vbot : ∀ e, ¬ V Bot e := fun e ⟨k, h⟩ => hB k (Ref.bot dF dT h)
  have vimp : ∀ {a b e}, F (Imp a b) → (V (Imp a b) e ↔ (V a e → V b e)) := by
    intro a b e f
    obtain ⟨fa, fb⟩ := hF.imp f
    constructor
    · rintro ⟨k, h⟩ ⟨l, h'⟩
      by_contra c
      obtain ⟨m, h2⟩ := nW fb c
      exact hB (max k (max l m)) (Ref.impY dF dT (mono (le_max_left _ _) h)
        (clN (mono ((le_max_left _ _).trans (le_max_right _ _)) h'))
        (clY (mono ((le_max_right _ _).trans (le_max_right _ _)) h2)))
    · intro h
      by_contra c
      obtain ⟨k, h1⟩ := nW f c
      by_cases va : V a e
      · obtain ⟨l, h2⟩ := h va
        refine hB (max k l) (Ref.impN dF dT (mono (le_max_left _ _) h1) ?_)
        exact Ref.close (a := b) (e := e) dF dT (by simp [mono (le_max_right k l) h2]) (by simp)
      · obtain ⟨l, h2⟩ := nW fa va
        refine hB (max k l) (Ref.impN dF dT (mono (le_max_left _ _) h1) ?_)
        exact clY (by simp [mono (le_max_right k l) h2])
  have vall : ∀ {a e}, F (All a) → (V (All a) e ↔ ∀ c, V a (pr c e)) := by
    intro a e f
    have fa := hF.all f
    constructor
    · rintro ⟨k, h⟩ c
      by_contra n
      obtain ⟨l, h2⟩ := nW fa n
      exact hB (max k l) (Ref.allY dF dT (mono (le_max_left _ _) h) (clY (mono (le_max_right k l) h2)))
    · intro h
      by_contra n
      by_cases r : Ref F T (pr (yes (All a) e) (B (pr (All a) e)))
      · obtain ⟨c, hc⟩ := (next_no f rfl r).2.2 a rfl
        exact no2 (h c) ⟨pr (All a) e + 1, by rw [BS]; exact hc⟩
      · exact n ⟨pr (All a) e + 1, by rw [BS, next_yes f rfl r]; simp⟩
  have veq : ∀ {i j e}, F (At 1 i j) → Ls e → (V (At 1 i j) e ↔ V (At 1 0 (nm 1)) (two (look e i) (look e j))) := by
    intro i j e f le
    constructor
    · rintro ⟨k, h⟩
      by_contra n
      obtain ⟨l, h2⟩ := nW hF.at1 n
      exact hB (max k l) (Ref.eqY dF dT (le.lp _) (le.lp _) (mono (le_max_left _ _) h) (clY (mono (le_max_right k l) h2)))
    · rintro ⟨k, h⟩
      by_contra n
      obtain ⟨l, h2⟩ := nW f n
      exact hB (max k l) (Ref.eqN dF dT (le.lp _) (le.lp _) (mono (le_max_right _ _) h2) (clN (mono (le_max_left k l) h)))
  have vme : ∀ {i j e}, F (At 2 i j) → Ls e → (V (At 2 i j) e ↔ V (At 2 0 (nm 1)) (two (look e i) (look e j))) := by
    intro i j e f le
    constructor
    · rintro ⟨k, h⟩
      by_contra n
      obtain ⟨l, h2⟩ := nW hF.at2 n
      exact hB (max k l) (Ref.memY dF dT (le.lp _) (le.lp _) (mono (le_max_left _ _) h) (clY (mono (le_max_right k l) h2)))
    · rintro ⟨k, h⟩
      by_contra n
      obtain ⟨l, h2⟩ := nW f n
      exact hB (max k l) (Ref.memN dF dT (le.lp _) (le.lp _) (mono (le_max_right _ _) h2) (clN (mono (le_max_left k l) h)))
  refine ⟨V, dV, vbot, vimp, vall, veq, vme, ?_, ?_, ?_, ?_⟩
  · intro c
    by_contra n
    obtain ⟨l, h2⟩ := nW hF.at1 n
    exact hB l (Ref.refl (clY h2))
  · rintro c d d' ⟨k, h⟩ ⟨l, h'⟩
    by_contra n
    obtain ⟨m, h2⟩ := nW hF.at1 n
    exact hB (max k (max l m)) (Ref.eqE dF dT (mono (le_max_left _ _) h)
      (mono ((le_max_left _ _).trans (le_max_right _ _)) h')
      (clY (mono ((le_max_right _ _).trans (le_max_right _ _)) h2)))
  · rintro c d c' d' ⟨k, h⟩ ⟨l, h'⟩ ⟨m, h2⟩
    by_contra n
    obtain ⟨o, h3⟩ := nW hF.at2 n
    refine hB (max (max k l) (max m o)) (Ref.eqM dF dT
      (mono ((le_max_left _ _).trans (le_max_left _ _)) h)
      (mono ((le_max_right _ _).trans (le_max_left _ _)) h')
      (mono ((le_max_left _ _).trans (le_max_right _ _)) h2)
      (clY (mono ((le_max_right _ _).trans (le_max_right _ _)) h3)))
  · intro a e ha
    by_contra n
    obtain ⟨m, h2⟩ := nW (hT a ha) n
    exact hB m (Ref.ax ha (clY h2))

omit dT in
theorem model_of {V : N → N → Prop} (B : Branch F T V) :
    ∃ (K : Type) (_ : Cd K) (k0 : K) (E : K → K → Prop) (D : N → N → Prop),
      Truth F k0 E D ∧ ∀ a, T a → ∀ w, D a w := by
  have dF := hF.d
  have dV := B.d
  obtain ⟨Q, hQ⟩ : ∃ Q : N → N → Prop, Q = fun c d => V (At 1 0 (nm 1)) (two c d) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : N → N → Prop, R = fun c d => V (At 2 0 (nm 1)) (two c d) := ⟨_, rfl⟩
  have dQ : Dp fun p : N × N => Q p.1 p.2 := by rw [hQ]; pdf
  have dRR : Dp fun p : N × N => R p.1 p.2 := by rw [hR]; pdf
  have refl : ∀ c, Q c c := by rw [hQ]; exact B.refl
  have euc : ∀ {c d d'}, Q c d → Q c d' → Q d d' := by rw [hQ]; exact B.euc
  have sym : ∀ {c d}, Q c d → Q d c := fun h => euc h (refl _)
  have tra : ∀ {c d e}, Q c d → Q d e → Q c e := fun h k => euc (sym h) k
  have cong : ∀ {c d c' d'}, Q c d → Q c' d' → R c c' → R d d' := by rw [hQ, hR]; exact B.cong
  have veq : ∀ {i j e}, F (At 1 i j) → Ls e → (V (At 1 i j) e ↔ Q (look e i) (look e j)) := by rw [hQ]; exact B.eq
  have vme : ∀ {i j e}, F (At 2 i j) → Ls e → (V (At 2 i j) e ↔ R (look e i) (look e j)) := by rw [hR]; exact B.mem
  have vbot := B.bot
  have vimp : ∀ {a b e}, F (Imp a b) → (V (Imp a b) e ↔ (V a e → V b e)) := B.imp
  have vall : ∀ {a e}, F (All a) → (V (All a) e ↔ ∀ c, V a (pr c e)) := B.all
  clear hQ hR
  -- independence of the choice of parameters
  have indep : ∀ {a}, F a → ∀ e e', Ls e → Ls e' → (∀ i, Q (look e i) (look e' i)) → (V a e ↔ V a e') := by
    intro a ha
    refine sind (P := fun a => F a → ∀ e e', Ls e → Ls e' → (∀ i, Q (look e i) (look e' i)) → (V a e ↔ V a e'))
      (by pdf) ?_ a ha
    intro a ih ha e e' l l' h
    rcases hF.cs a ha with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨c, d, rfl, k1, k2⟩ | ⟨c, rfl, k⟩
    · exact iff_of_false (vbot _) (vbot _)
    · rw [veq ha l, veq ha l']
      exact ⟨fun q => tra (tra (sym (h i)) q) (h j), fun q => tra (tra (h i) q) (sym (h j))⟩
    · rw [vme ha l, vme ha l']
      exact ⟨fun q => cong (h i) (h j) q, fun q => cong (sym (h i)) (sym (h j)) q⟩
    · rw [vimp ha, vimp ha, ih c (lt_Imp1 _ _) k1 e e' l l' h, ih d (lt_Imp2 _ _) k2 e e' l l' h]
    · rw [vall ha, vall ha]
      refine forall_congr' fun x => ih c (lt_All _) k _ _ (ls_cons.mpr l) (ls_cons.mpr l') fun i => ?_
      rcases cases i with rfl | ⟨i, rfl⟩
      · simp [refl]
      · simp [h]
  -- the elements: least representatives
  have dK : Dp fun c : N => ∀ d, Q c d → c ≤ d := by pdf
  let K := {c : N // ∀ d, Q c d → c ≤ d}
  letI cK : Cd K := Cd.sub dK
  have rep : ∀ c, ∃ k : K, Q c k.1 := by
    intro c
    have := mu_spec (P := fun d => Q c d) (by pdf) (refl c)
    exact ⟨⟨_, fun d hd => this.2 d (tra this.1 hd)⟩, this.1⟩
  have ueq : ∀ k l : K, Q k.1 l.1 → k = l := fun k l h =>
    Subtype.ext (le_antisymm (k.2 _ h) (l.2 _ (sym h)))
  obtain ⟨k0, hk0⟩ := rep 0
  have dval : Df fun k : K => k.1 := Df.el (A := K)
  have dv := Df.va0 k0
  let Rl : N → N → Prop := fun w e => Ls e ∧ ∀ i, Q (look e i) (va k0 w i).1
  have rl : ∀ w, ∃ e, Rl w e := by
    refine lind (P := fun w => ∃ e, Rl w e) (by dsimp only [Rl]; pdf) ?_ ?_
    · exact fun z hz => ⟨0, ls_nil, fun i => by rw [look_nil, va, look_not hz, at0_z]; exact hk0⟩
    · rintro x l ⟨e, h1, h2⟩
      refine ⟨pr (at0 k0 x).1 e, ls_cons.mpr h1, fun i => ?_⟩
      rcases cases i with rfl | ⟨i, rfl⟩
      · simp only [look_z, va]; exact refl _
      · rw [look_S, va_S]; exact h2 i
  let D : N → N → Prop := fun a w => ∃ e, Rl w e ∧ V a e
  have De : ∀ {a w e}, F a → Rl w e → (D a w ↔ V a e) := fun f r =>
    ⟨fun ⟨e', r', h⟩ => (indep f _ _ r'.1 r.1 fun i => tra (r'.2 i) (sym (r.2 i))).mp h, fun h => ⟨_, r, h⟩⟩
  refine ⟨K, cK, k0, fun x y => R x.1 y.1, D, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [D, Rl]; pdf
  · rintro w ⟨e, _, h⟩; exact vbot e h
  · intro i j w f
    obtain ⟨e, r⟩ := rl w
    rw [De f r, veq f r.1]
    exact ⟨fun q => ueq _ _ (tra (tra (sym (r.2 i)) q) (r.2 j)), fun q => tra (r.2 i) (q ▸ sym (r.2 j))⟩
  · intro i j w f
    obtain ⟨e, r⟩ := rl w
    rw [De f r, vme f r.1]
    exact ⟨cong (r.2 i) (r.2 j), cong (sym (r.2 i)) (sym (r.2 j))⟩
  · intro a b w f
    obtain ⟨e, r⟩ := rl w
    rw [De f r, De (hF.imp f).1 r, De (hF.imp f).2 r, vimp f]
  · intro a w f
    obtain ⟨e, r⟩ := rl w
    have cons : ∀ x : K, Rl (pr (cd x) w) (pr x.1 e) := fun x => ⟨ls_cons.mpr r.1, fun i => by
      rcases cases i with rfl | ⟨i, rfl⟩
      · simp [refl]
      · rw [look_S, va_S]; exact r.2 i⟩
    rw [De f r, vall f]
    constructor
    · exact fun h x => (De (hF.all f) (cons x)).mpr (h x.1)
    · intro h c
      obtain ⟨x, hx⟩ := rep c
      refine (indep (hF.all f) _ _ (ls_cons.mpr r.1) (ls_cons.mpr r.1) fun i => ?_).mp
        ((De (hF.all f) (cons x)).mp (h x))
      rcases cases i with rfl | ⟨i, rfl⟩
      · simp [sym hx]
      · simp [refl]
  · intro a ha w
    obtain ⟨e, r⟩ := rl w
    exact ⟨e, r, B.ax ha⟩

theorem complete (hT : ∀ a, T a → F a) (con : Con F T) :
    ∃ (K : Type) (_ : Cd K) (k0 : K) (E : K → K → Prop) (D : N → N → Prop),
      Truth F k0 E D ∧ ∀ a, T a → ∀ w, D a w :=
  (full_branch hF dT hT con).elim fun _ B => model_of hF B
end PAProof
