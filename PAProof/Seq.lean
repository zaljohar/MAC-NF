import PAProof.Tactic

/-! # Induction, finite sequences, recursion in N -/

namespace PAProof
variable [G : Gnd]

theorem ind {P : N → Prop} (h : Dp P) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : N) : P n :=
  induct h.on h0 (fun n k => S_eq n ▸ hs n k) n
theorem sind {P : N → Prop} (h : Dp P) (hs : ∀ n, (∀ m < n, P m) → P n) (n : N) : P n := by
  refine hs n (ind (P := fun n => ∀ m < n, P m) (by pdf) (fun m h => ?_) (fun n ih m hm => ?_) n)
  · exact absurd h (not_lt.mpr (zero_le' m))
  · rcases (lt_succ.mp hm).lt_or_eq with h | rfl
    · exact ih m h
    · exact hs m ih
theorem least {P : N → Prop} (h : Dp P) {n : N} (hn : P n) : ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  by_contra c
  push_neg at c
  exact sind (P := fun n => ¬ P n) h.not (fun n ih k => by obtain ⟨m, a, b⟩ := c n k; exact ih m a b) n hn

/-! ## Remainders -/
theorem divmod (a : N) {m : N} (hm : 0 < m) : ∃ q r, a = q * m + r ∧ r < m := by
  refine ind (P := fun a => ∃ q r, a = q * m + r ∧ r < m) (by pdf) ⟨0, 0, by ring, hm⟩ ?_ a
  rintro _ ⟨q, r, rfl, h⟩
  rcases (lt_iff.mp h).lt_or_eq with k | k
  · exact ⟨q, r + 1, by ring, k⟩
  · exact ⟨q + 1, 0, by rw [← k]; ring, hm⟩
theorem mod_uniq {m q r q' r' : N} (hr : r < m) (hr' : r' < m) (h : q * m + r = q' * m + r') : r = r' := by
  have key : ∀ {q r q' r' : N}, r' < m → q * m + r = q' * m + r' → ¬ q' < q := by
    intro q r q' r' hr h l
    obtain ⟨d, rfl⟩ := lt_iff.mp l
    have : m + d * m + r = r' := add_left_cancel (a := q' * m) (by rw [← h]; ring)
    exact absurd hr (not_lt.mpr ⟨d * m + r, by rw [← this]; ring⟩)
  have : q = q' := le_antisymm (not_lt.mp (key hr' h)) (not_lt.mp (key hr h.symm))
  subst this; exact add_left_cancel h

/-- r is the remainder of a modulo m. -/
def Rm (a m r : N) : Prop := r < m ∧ ∃ q, a = q * m + r
theorem Rm.uniq {a m r r' : N} (h : Rm a m r) (h' : Rm a m r') : r = r' := by
  obtain ⟨a1, q, rfl⟩ := h; obtain ⟨a2, q', e⟩ := h'; exact mod_uniq a1 a2 e

/-- The i-th modulus. -/
def md (b i : N) : N := (i + 1) * b + 1
theorem md_pos (b i : N) : 0 < md b i := lt_succ.mpr (zero_le' _)

/-- P is invertible modulo m. -/
def Cop (P m : N) : Prop := ∃ u v, u * P = v * m + 1
theorem Cop.mul {P Q m : N} (h : Cop P m) (k : Cop Q m) : Cop (P * Q) m := by
  obtain ⟨u, v, h⟩ := h; obtain ⟨u', v', k⟩ := k
  exact ⟨u * u', v * v' * m + v + v', by
    calc u * u' * (P * Q) = (u * P) * (u' * Q) := by ring
      _ = _ := by rw [h, k]; ring⟩
theorem cop_md {b i d : N} (h : ∃ c, b = (d + 1) * c) : Cop (md b i) (md b (i + d + 1)) := by
  obtain ⟨c, h⟩ := h
  refine ⟨1 + (i+1) * (i+d+2) * c * ((i+d+2) * b), (i+1)*b + (i+1)*(i+1)*(i+d+2)*b*c, ?_⟩
  have e : (i+1) * (i+d+2) * c * ((i+d+2) * b) * md b i =
      (i+1)*(i+1)*(i+d+2)*b*c * md b (i+d+1) + (i+1)*(i+d+2)*b * ((d+1)*c) := by unfold md; ring
  rw [add_mul, e, ← h]; unfold md; ring

/-- Values bounded by m, with n ≤ m, are read off from one pair of numbers. -/
theorem crt {f : N → N} (hf : Df f) {n b : N} (hb : ∀ d < n, ∃ c, b = (d + 1) * c)
    (hv : ∀ i < n, f i ≤ b) : ∃ a, ∀ i < n, Rm a (md b i) (f i) := by
  have : ∀ k : N, k ≤ n → ∃ a P, (∀ i < k, Rm a (md b i) (f i) ∧ ∃ t, P = t * md b i) ∧
      ∀ j < n, k ≤ j → Cop P (md b j) := by
    refine ind (P := fun k => k ≤ n → ∃ a P, (∀ i < k, Rm a (md b i) (f i) ∧ ∃ t, P = t * md b i) ∧
      ∀ j < n, k ≤ j → Cop P (md b j)) (by unfold Rm Cop md; pdf) ?_ ?_
    · exact fun _ => ⟨0, 1, fun i h => absurd h (not_lt.mpr (zero_le' i)), fun j _ _ => ⟨1, 0, by ring⟩⟩
    · intro k ih hk
      obtain ⟨a, P, h1, h2⟩ := ih (le_trans ⟨1, rfl⟩ hk)
      have kn : k < n := lt_iff.mpr hk
      obtain ⟨u, v, e⟩ := h2 k kn le_rfl
      refine ⟨a + P * (u * (f k + a * ((k+1) * b))), P * md b k, ?_, ?_⟩
      · intro i hi
        rcases (lt_succ.mp hi).lt_or_eq with l | rfl
        · obtain ⟨⟨l1, q, l2⟩, t, l3⟩ := h1 i l
          refine ⟨⟨l1, q + t * (u * (f k + a * ((k+1) * b))), ?_⟩, t * md b k, by rw [l3]; ring⟩
          rw [show (q + t * (u * (f k + a * ((k+1) * b)))) * md b i + f i = (q * md b i + f i) + t * md b i * (u * (f k + a * ((k+1) * b))) by ring, ← l2, ← l3]
        · refine ⟨⟨?_, v * (f i + a * ((i+1) * b)) + a, ?_⟩, P, rfl⟩
          · refine lt_succ.mpr ((hv i kn).trans ⟨i * b, by ring⟩)
          · have : P * (u * (f i + a * ((i+1) * b))) = (u * P) * (f i + a * ((i+1) * b)) := by ring
            rw [this, e]; unfold md; ring
      · intro j hj kj
        refine (h2 j hj (le_trans ⟨1, rfl⟩ kj)).mul ?_
        obtain ⟨d, rfl⟩ := kj
        have : k + 1 + d = k + d + 1 := by ring
        rw [this] at hj ⊢
        exact cop_md (hb d (lt_of_le_of_lt ⟨k + 1, by ring⟩ hj))
  obtain ⟨a, P, h, _⟩ := this n le_rfl
  exact ⟨a, fun i hi => (h i hi).1⟩

/-- A definable function is bounded below any number. -/
theorem bounded {f : N → N} (hf : Df f) (n : N) : ∃ B, ∀ i < n, f i < B := by
  refine ind (P := fun n => ∃ B, ∀ i < n, f i < B) (by pdf) ⟨0, fun i h => absurd h (not_lt.mpr (zero_le' i))⟩ ?_ n
  rintro n ⟨B, h⟩
  refine ⟨B + f n + 1, fun i hi => ?_⟩
  rcases (lt_succ.mp hi).lt_or_eq with l | rfl
  · exact lt_of_lt_of_le (h i l) ⟨f n + 1, by ring⟩
  · exact lt_succ.mpr ⟨B, by ring⟩
theorem divisible (n : N) : ∃ b, n ≤ b ∧ ∀ d < n, ∃ c, b = (d + 1) * c := by
  refine ind (P := fun n => ∃ b, n ≤ b ∧ ∀ d < n, ∃ c, b = (d + 1) * c) (by pdf)
    ⟨0, le_rfl, fun i h => absurd h (not_lt.mpr (zero_le' i))⟩ ?_ n
  rintro n ⟨b, hb, h⟩
  rcases cases b with rfl | ⟨b, rfl⟩
  · obtain rfl : n = 0 := le_antisymm hb (zero_le' n)
    refine ⟨1, by rw [zero_add], fun d hd => ⟨1, ?_⟩⟩
    rw [le_antisymm (lt_succ.mp hd) (zero_le' d)]; ring
  · refine ⟨(b + 1) * (n + 1), ⟨b * (n + 1), by ring⟩, fun d hd => ?_⟩
    rcases (lt_succ.mp hd).lt_or_eq with l | rfl
    · obtain ⟨c, e⟩ := h d l; exact ⟨c * (n + 1), by rw [e]; ring⟩
    · exact ⟨b + 1, by ring⟩

/-! ## Finite sequences -/

/-- The i-th entry of the sequence coded by s. -/
noncomputable def get (s i : N) : N := by
  classical exact if h : ∃ r, ∃ a b, s = pr a b ∧ Rm a (md b i) r then Classical.choose h else 0
theorem get_eq {a b i r : N} (h : Rm a (md b i) r) : get (pr a b) i = r := by
  classical
  have e : ∃ r, ∃ a' b', pr a b = pr a' b' ∧ Rm a' (md b' i) r := ⟨r, a, b, rfl, h⟩
  unfold get
  rw [dif_pos e]
  obtain ⟨a', b', e1, e2⟩ := Classical.choose_spec e
  obtain ⟨rfl, rfl⟩ := pr_inj e1
  exact e2.uniq h
theorem Df.get0 : Df fun p : N × N => get p.1 p.2 := by
  classical
  refine Df.of_graph (R := fun p r => (∃ a b, p.1 = pr a b ∧ Rm a (md b p.2) r) ∨
    (¬ (∃ r a b, p.1 = pr a b ∧ Rm a (md b p.2) r) ∧ r = 0)) (by unfold Rm md; pdf) ?_
  rintro ⟨s, i⟩ r
  dsimp only
  by_cases h : ∃ r, ∃ a b, s = pr a b ∧ Rm a (md b i) r
  · obtain ⟨r', a, b, rfl, k⟩ := h
    rw [get_eq k]
    constructor
    · rintro rfl; exact .inl ⟨a, b, rfl, k⟩
    · rintro (⟨a', b', e, l⟩ | ⟨l, _⟩)
      · obtain ⟨rfl, rfl⟩ := pr_inj e; exact k.uniq l
      · exact (l ⟨_, _, _, rfl, k⟩).elim
  · unfold get
    rw [dif_neg h]
    constructor
    · rintro rfl; exact .inr ⟨h, rfl⟩
    · rintro (k | k)
      · exact (h ⟨r, k⟩).elim
      · exact k.2.symm
@[pdf] theorem Df.get' {X : Type} [Cd X] {f g : X → N} (h : Df f) (k : Df g) :
    Df fun x => get (f x) (g x) := Df.get0.comp2 h k
/-- Any definable function restricted to the numbers below n is coded. -/
theorem code_rm {f : N → N} (hf : Df f) (n : N) : ∃ a b, ∀ i < n, Rm a (md b i) (f i) := by
  obtain ⟨B, hB⟩ := bounded hf n
  obtain ⟨b, h1, h2⟩ := divisible (n + B)
  obtain ⟨a, h⟩ := crt hf (n := n) (b := b) (fun d hd => h2 d (lt_of_lt_of_le hd ⟨B, rfl⟩))
    (fun i hi => (hB i hi).le.trans (le_trans ⟨n, by ring⟩ h1))
  exact ⟨a, b, h⟩
theorem code_ex {f : N → N} (hf : Df f) (n : N) : ∃ s, ∀ i < n, get s i = f i := by
  obtain ⟨a, b, h⟩ := code_rm hf n
  exact ⟨pr a b, fun i hi => get_eq (h i hi)⟩

/-! ## Recursion -/
section
variable {X A : Type} [Cd X] [Cd A]

theorem rec_ex {a0 : X → A} {h : X → N → A → A} (ha : Df a0) (hh : Df fun p : X × N × A => h p.1 p.2.1 p.2.2) :
    ∃ F : X → N → A, (Df fun p : X × N => F p.1 p.2) ∧ (∀ x, F x 0 = a0 x) ∧
      ∀ x n, F x (n+1) = h x n (F x n) := by
  let Is : X → N → N → Prop := fun x n s => get s 0 = Cd.el (a0 x) ∧
    ∀ i < n, ∃ a : A, Cd.el a = get s i ∧ get s (i+1) = Cd.el (h x i a)
  have dIs : Dp fun p : X × N × N => Is p.1 p.2.1 p.2.2 := by
    have := Df.el (A := A)
    dsimp only [Is]; pdf
  have ex : ∀ x n, ∃ s, Is x n s ∧ ∃ a : A, get s n = Cd.el a := by
    intro x
    refine ind (by have := Df.el (A := A); pdf) ?_ ?_
    · obtain ⟨s, hs⟩ := code_ex (f := fun _ => Cd.el (a0 x)) (.const _) 1
      have := hs 0 (lt_iff.mpr (by rw [zero_add]))
      exact ⟨s, ⟨this, fun i h => absurd h (not_lt.mpr (zero_le' i))⟩, _, this⟩
    · rintro n ⟨s, ⟨h0, h1⟩, a, ha⟩
      classical
      obtain ⟨t, ht⟩ := code_ex (f := fun i => if i ≤ n then get s i else Cd.el (h x n a)) (by pdf) (n+1+1)
      have low : ∀ i ≤ n, get t i = get s i := fun i hi => by
        rw [ht i (lt_succ.mpr (hi.trans ⟨1, rfl⟩))]; simp [hi]
      have top : get t (n+1) = Cd.el (h x n a) := by
        rw [ht _ (lt_succ.mpr le_rfl)]; simp [not_le.mpr (lt_succ.mpr (le_refl n))]
      refine ⟨t, ⟨by rw [low 0 (zero_le' n)]; exact h0, fun i hi => ?_⟩, _, top⟩
      rcases (lt_succ.mp hi).lt_or_eq with l | rfl
      · obtain ⟨b, k1, k2⟩ := h1 i l
        exact ⟨b, by rw [low i l.le]; exact k1, by rw [low _ (lt_iff.mp l)]; exact k2⟩
      · exact ⟨a, by rw [low i le_rfl, ha], top⟩
  have un : ∀ x n s t, Is x n s → Is x n t → ∀ i ≤ n, get s i = get t i := by
    intro x n s t hs ht
    refine ind (by pdf) ?_ ?_
    · exact fun _ => hs.1.trans ht.1.symm
    · intro i ih hi
      obtain ⟨a, a1, a2⟩ := hs.2 i (lt_iff.mpr hi)
      obtain ⟨b, b1, b2⟩ := ht.2 i (lt_iff.mpr hi)
      obtain rfl := Cd.inj (a1.trans ((ih (le_trans ⟨1, rfl⟩ hi)).trans b1.symm))
      rw [a2, b2]
  have ex' : ∀ x n, ∃ a : A, ∃ s, Is x n s ∧ get s n = Cd.el a := fun x n => by
    obtain ⟨s, h, a, k⟩ := ex x n; exact ⟨a, s, h, k⟩
  choose F hF using ex'
  have FE : ∀ x n a s, Is x n s → get s n = Cd.el a → F x n = a := by
    intro x n a s h k
    obtain ⟨t, h', k'⟩ := hF x n
    exact Cd.inj (k'.symm.trans ((un x n t s h' h n le_rfl).trans k))
  refine ⟨F, ?_, fun x => ?_, fun x n => ?_⟩
  · refine Df.of_graph (R := fun p a => ∃ s, Is p.1 p.2 s ∧ get s p.2 = Cd.el a)
      (by have := Df.el (A := A); pdf) ?_
    rintro ⟨x, n⟩ a
    exact ⟨fun e => e ▸ hF x n, fun ⟨s, h, k⟩ => FE x n a s h k⟩
  · obtain ⟨s, h, k⟩ := hF x 0
    exact FE x 0 _ s h h.1
  · obtain ⟨s, h, k⟩ := hF x (n+1)
    obtain ⟨a, k1, k2⟩ := h.2 n (lt_succ.mpr le_rfl)
    have : F x n = a := FE x n a s ⟨h.1, fun i hi => h.2 i (hi.trans (lt_succ.mpr le_rfl))⟩ k1.symm
    rw [this]; exact FE x (n+1) _ s h k2

theorem Df.sep {f : X → N → A} (h : Df fun p : X × N => f p.1 p.2) (x : X) : Df (f x) :=
  Df.comp h ((Df.const x).pair Df.id')

/-- The least number with a definable property. -/
noncomputable def mu (P : N → Prop) : N := by
  classical exact if h : ∃ m, P m ∧ ∀ k < m, ¬ P k then Classical.choose h else 0
theorem mu_spec {P : N → Prop} (h : Dp P) {n : N} (hn : P n) : P (mu P) ∧ ∀ k, P k → mu P ≤ k := by
  have e := least h hn
  unfold mu; rw [dif_pos e]
  exact ⟨(Classical.choose_spec e).1, fun k hk => not_lt.mp fun l => (Classical.choose_spec e).2 k l hk⟩
theorem Df.mu {P : X → N → Prop} (h : Dp fun p : X × N => P p.1 p.2) (e : ∀ x, ∃ n, P x n) :
    Df fun x => mu (P x) := by
  refine Df.of_graph (R := fun x m => P x m ∧ ∀ k, P x k → m ≤ k) (by pdf) fun x m => ?_
  obtain ⟨n, hn⟩ := e x
  have := mu_spec (h.slice x) hn
  constructor
  · rintro rfl; exact this
  · exact fun k => le_antisymm (this.2 m k.1) (k.2 _ this.1)

/-- Replace entry n of s by v. The entries below n are kept. -/
noncomputable def ext (s n v : N) : N := mu fun t => (∀ i < n, get t i = get s i) ∧ get t n = v
theorem ext_ex (s n v : N) : ∃ t, (∀ i < n, get t i = get s i) ∧ get t n = v := by
  classical
  obtain ⟨t, ht⟩ := code_ex (f := fun i => if i < n then get s i else v) (by pdf) (n+1)
  exact ⟨t, fun i hi => by rw [ht i (hi.trans (lt_succ.mpr le_rfl))]; simp [hi],
    by rw [ht n (lt_succ.mpr le_rfl)]; simp⟩
theorem Df.ext0 : Df fun p : N × N × N => ext p.1 p.2.1 p.2.2 := by
  unfold ext
  exact Df.mu (P := fun (p : N × N × N) t => (∀ i < p.2.1, get t i = get p.1 i) ∧ get t p.2.1 = p.2.2)
    (by pdf) fun p => ext_ex _ _ _
@[pdf] theorem Df.ext' {f g k : X → N} (h : Df f) (h' : Df g) (h'' : Df k) :
    Df fun x => ext (f x) (g x) (k x) := Df.ext0.comp3 h h' h''
theorem ext_spec (s n v : N) : (∀ i < n, get (ext s n v) i = get s i) ∧ get (ext s n v) n = v := by
  obtain ⟨t, h⟩ := ext_ex s n v
  exact (mu_spec (P := fun t => (∀ i < n, get t i = get s i) ∧ get t n = v) (by pdf) h).1
theorem ext_lt {s n v i : N} (h : i < n) : get (ext s n v) i = get s i := (ext_spec s n v).1 i h
theorem ext_top (s n v : N) : get (ext s n v) n = v := (ext_spec s n v).2

/-- Course-of-values recursion. The step sees a code of all earlier values. -/
theorem wrec_ex {H : X → N → N → N} (hH : Df fun p : X × N × N => H p.1 p.2.1 p.2.2) :
    ∃ F : X → N → N, (Df fun p : X × N => F p.1 p.2) ∧
      ∀ x n, ∃ s, (∀ i < n, get s i = F x i) ∧ F x n = H x n s := by
  obtain ⟨T, dT, T0, TS⟩ := rec_ex (X := X) (A := N) (a0 := fun _ => 0)
    (h := fun x n s => ext s n (H x n s)) (.const _) (by pdf)
  refine ⟨fun x n => H x n (T x n), by pdf, fun x n => ⟨T x n, ?_, rfl⟩⟩
  have d := Df.sep dT x
  have d' := fun x => Df.sep (f := fun p : X × N => H p.1 p.2) (x := x)
  refine ind (P := fun n => ∀ i < n, get (T x n) i = H x i (T x i)) (by pdf) ?_ ?_ n
  · exact fun i h => absurd h (not_lt.mpr (zero_le' i))
  · intro n ih i hi
    rw [TS]
    rcases (lt_succ.mp hi).lt_or_eq with l | rfl
    · rw [ext_lt l]; exact ih i l
    · exact ext_top _ _ _
end
end PAProof
