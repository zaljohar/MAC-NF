import ExactMac.Internal.Numbers

/-!
# A standard finite tower of power types

Only the levels with standard index are used, so no internal sequence of
power sets is required. Each level has injective codes for pairs and for
numbers. No choice is made: sequences of subsets are coded as one subset.
-/

namespace ExactMac.Internal
variable [G : Gnd]

section
variable {A B C : Type} [Int A] [Int B] [Int C]

structure Rich (K : Type) [Int K] where
  nu : N → K
  dnu : Df nu
  nu_inj : ∀ {m n}, nu m = nu n → m = n
  pr : K → K → K
  dpr : Df fun p : K × K => pr p.1 p.2
  pr_inj : ∀ {a b c d}, pr a b = pr c d → a = c ∧ b = d

/-- Pairing on subsets from two injections with disjoint ranges. -/
theorem rich_of {l r : A → A} (dl : Df l) (dr : Df r) (hl : ∀ {a b}, l a = l b → a = b)
    (hr : ∀ {a b}, r a = r b → a = b) (dis : ∀ a b, l a ≠ r b)
    {nu : N → A} (dn : Df nu) (hn : ∀ {m n}, nu m = nu n → m = n) : Nonempty (Rich (Pow A)) := by
  let pr : Pow A → Pow A → Pow A := fun s t =>
    ⟨fun x => (∃ a, s a ∧ x = l a) ∨ ∃ a, t a ∧ x = r a, by df⟩
  have hL : ∀ s t a, pr s t (l a) ↔ s a := fun s t a =>
    ⟨by rintro (⟨b, h, e⟩ | ⟨b, h, e⟩)
        · exact hl e ▸ h
        · exact absurd e (dis _ _), fun h => .inl ⟨a, h, rfl⟩⟩
  have hR : ∀ s t a, pr s t (r a) ↔ t a := fun s t a =>
    ⟨by rintro (⟨b, h, e⟩ | ⟨b, h, e⟩)
        · exact absurd e.symm (dis _ _)
        · exact hr e ▸ h, fun h => .inr ⟨a, h, rfl⟩⟩
  refine ⟨{ nu := fun n => ⟨fun x => x = nu n, by df⟩, dnu := by df, nu_inj := ?_,
            pr := pr, dpr := by dsimp only [pr]; df, pr_inj := ?_ }⟩
  · intro m n h
    have : (⟨fun x => x = nu m, by df⟩ : Pow A) (nu n) := h ▸ rfl
    exact hn (Eq.symm this)
  · intro a b c d h
    exact ⟨Pow.ext fun x => by rw [← hL a b, h, hL], Pow.ext fun x => by rw [← hR a b, h, hR]⟩

theorem rich_pow (R : Rich A) : Nonempty (Rich (Pow A)) := by
  have hd := R.dpr
  have hn := R.dnu
  refine rich_of (l := R.pr (R.nu (num 0))) (r := R.pr (R.nu (num 1))) (by df) (by df)
    (fun h => (R.pr_inj h).2) (fun h => (R.pr_inj h).2) (fun a b h => ?_) R.dnu R.nu_inj
  exact absurd (num_inj (R.nu_inj (R.pr_inj h).1)) (by decide)

theorem rich_base : Nonempty (Rich (Pow N)) := by
  obtain ⟨d, dd, d0, ds⟩ := iterate zero (f := fun n : N => S (S n)) (by df)
  have zs : ∀ n, d n = zero → n = zero := fun n h => by
    rcases num_cases n with rfl | ⟨m, rfl⟩
    · rfl
    · exact absurd ((ds m).symm.trans h) (S_ne _)
  have inj : ∀ a b, d a = d b → a = b := by
    refine ind (by df) (fun b h => (zs b (h.symm.trans d0)).symm) fun n ih b h => ?_
    rcases num_cases b with rfl | ⟨m, rfl⟩
    · exact zs _ (h.trans d0)
    · rw [ds, ds] at h; exact congrArg S (ih m (S_inj (S_inj h)))
  have dis : ∀ a b, d a ≠ S (d b) := by
    refine ind (P := fun a => ∀ b, d a ≠ S (d b)) (by df)
      (fun b h => S_ne _ (h.symm.trans d0)) fun n ih b h => ?_
    rcases num_cases b with rfl | ⟨m, rfl⟩
    · rw [ds, d0] at h; exact S_ne _ (S_inj h)
    · rw [ds, ds] at h; exact ih m (S_inj (S_inj h))
  exact rich_of (l := d) (r := fun n => S (d n)) dd (by df) (inj _ _)
    (fun h => inj _ _ (S_inj h)) dis (nu := fun n => n) Df.id' id

/-! ## The levels -/

private noncomputable def bundle : ℕ → (T : Type) × Int T
  | 0 => ⟨Pow N, inferInstance⟩
  | n+1 => letI := (bundle n).2; ⟨Pow (Pow (bundle n).1), inferInstance⟩

def T (n : ℕ) : Type := (bundle n).1
noncomputable instance (n : ℕ) : Int (T n) := (bundle n).2

/-- The type whose subsets form the next level. -/
abbrev Q (n : ℕ) : Type := Pow (T n)
def opn {n : ℕ} (x : T (n+1)) : Pow (Q n) := x
def cls {n : ℕ} (x : Pow (Q n)) : T (n+1) := x
theorem Df.opn0 {n : ℕ} : Df (opn : T (n+1) → Pow (Q n)) := Df.id' (A := Pow (Q n))
theorem Df.cls0 {n : ℕ} : Df (cls : Pow (Q n) → T (n+1)) := Df.id' (A := Pow (Q n))

theorem rich_T : ∀ n, Nonempty (Rich (T n))
  | 0 => rich_base
  | n+1 => by
    obtain ⟨r⟩ := rich_T n; obtain ⟨r⟩ := rich_pow r; exact rich_pow r
noncomputable def RT (n : ℕ) : Rich (T n) := Classical.choice (rich_T n)
noncomputable def RQ (n : ℕ) : Rich (Q n) := Classical.choice (rich_pow (RT n))

theorem map_inj {f : A → B} (hf : Df f) (i : ∀ {a b}, f a = f b → a = b) {s t : Pow A}
    (h : s.map f hf = t.map f hf) : s = t := by
  have k : ∀ (s : Pow A) a, s.map f hf (f a) ↔ s a := fun s a =>
    ⟨fun ⟨b, hb, e⟩ => i e ▸ hb, fun h => ⟨a, h, rfl⟩⟩
  exact Pow.ext fun a => by rw [← k s, h, k]

/-- An internal injection. -/
def Emb (A B : Type) [Int A] [Int B] : Prop := ∃ f : A → B, Df f ∧ ∀ {a b}, f a = f b → a = b
theorem Emb.refl : Emb A A := ⟨fun a => a, Df.id', id⟩
theorem Emb.trans (h : Emb A B) (k : Emb B C) : Emb A C := by
  obtain ⟨f, hf, i⟩ := h; obtain ⟨g, hg, j⟩ := k
  exact ⟨fun a => g (f a), hg.comp hf, fun e => i (j e)⟩
theorem Emb.pow (h : Emb A B) : Emb (Pow A) (Pow B) := by
  obtain ⟨f, hf, i⟩ := h; exact ⟨fun s => s.map f hf, by df, map_inj hf i⟩
theorem Emb.sing : Emb A (Pow A) := ⟨fun a => ⟨fun x => x = a, by df⟩, by df, fun {a b} h => by
  have h : (⟨fun x => x = a, by df⟩ : Pow A) = ⟨fun x => x = b, by df⟩ := h
  have : (⟨fun x => x = b, by df⟩ : Pow A) a := h ▸ rfl
  exact this⟩
theorem Emb.nat (R : Rich A) : Emb N A := ⟨R.nu, R.dnu, R.nu_inj⟩
theorem Emb.prod (R : Rich C) (h : Emb A C) (k : Emb B C) : Emb (A × B) C := by
  obtain ⟨f, hf, i⟩ := h; obtain ⟨g, hg, j⟩ := k
  have := R.dpr
  exact ⟨fun p => R.pr (f p.1) (g p.2), by df, fun e =>
    Prod.ext (i (R.pr_inj e).1) (j (R.pr_inj e).2)⟩
theorem Emb.next (n : ℕ) : Emb (T n) (T (n+1)) := Emb.sing.trans (Emb.sing (A := Q n))
theorem Emb.le {a b : ℕ} (h : a ≤ b) : Emb (T a) (T b) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact ih.trans (.next _)

/-- Coherent embeddings of the lower levels into one level. -/
theorem levels : ∀ m, ∃ j : ∀ i, T i → T m, (∀ i, i ≤ m → Df (j i) ∧ ∀ {a b}, j i a = j i b → a = b) ∧
    ∀ i k, i ≤ k → k ≤ m → ∀ s, ∃ t, j k t = j i s := by
  intro m
  induction m with
  | zero =>
    refine ⟨fun i => if h : i = 0 then h ▸ fun x => x else fun _ => (RT 0).nu zero, ?_, ?_⟩
    · intro i hi; obtain rfl : i = 0 := by omega
      exact ⟨Df.id', id⟩
    · intro i k h h'; obtain rfl : k = 0 := by omega
      obtain rfl : i = 0 := by omega
      exact fun s => ⟨s, rfl⟩
  | succ m ih =>
    obtain ⟨j, hj, hm⟩ := ih
    obtain ⟨u, du, iu⟩ := Emb.next m
    let J : ∀ i, T i → T (m+1) := fun i => if h : i = m+1 then h ▸ fun x => x else fun x => u (j i x)
    have J1 : J (m+1) = fun x => x := by simp [J]
    have J2 : ∀ i, i ≤ m → J i = fun x => u (j i x) := fun i hi => by
      have : i ≠ m+1 := by omega
      simp [J, this]
    refine ⟨J, ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_ge m i with h | h
      · obtain rfl : i = m+1 := by omega
        rw [J1]; exact ⟨Df.id', id⟩
      · rw [J2 i h]; exact ⟨du.comp (hj i h).1, fun e => (hj i h).2 (iu e)⟩
    · intro i k h h' s
      rcases Nat.lt_or_ge m k with l | l
      · obtain rfl : k = m+1 := by omega
        rw [J1]; exact ⟨_, rfl⟩
      · rw [J2 k l, J2 i (by omega)]
        obtain ⟨t, ht⟩ := hm i k h l s
        exact ⟨t, congrArg u ht⟩

/-! ## Codes -/

/-- Eight sets of coordinates coded by one member of a level. -/
theorem code8 {A1 A2 A3 A4 A5 A6 A7 A8 : Type} [Int A1] [Int A2] [Int A3] [Int A4] [Int A5]
    [Int A6] [Int A7] [Int A8] {k : ℕ} (h1 : Emb A1 (Q k)) (h2 : Emb A2 (Q k)) (h3 : Emb A3 (Q k))
    (h4 : Emb A4 (Q k)) (h5 : Emb A5 (Q k)) (h6 : Emb A6 (Q k)) (h7 : Emb A7 (Q k))
    (h8 : Emb A8 (Q k)) :
    Emb (Pow A1 × Pow A2 × Pow A3 × Pow A4 × Pow A5 × Pow A6 × Pow A7 × Pow A8) (T (k+1)) := by
  obtain ⟨R⟩ := rich_pow (RQ k)
  exact .prod R h1.pow (.prod R h2.pow (.prod R h3.pow (.prod R h4.pow (.prod R h5.pow
    (.prod R h6.pow (.prod R h7.pow h8.pow))))))

/-- A function from an index type to subsets of K, coded by one subset. -/
theorem family {K : Type} [Int K] (R : Rich K) :
    ∃ f : Pow (K × Pow K) → Pow K, Df f ∧ ∀ s t : Pow (K × Pow K),
      (∀ k a b, s (k, a) → s (k, b) → a = b) → (∀ k a b, t (k, a) → t (k, b) → a = b) →
      f s = f t → s = t := by
  have dp := R.dpr
  have dn := R.dnu
  let f : Pow (K × Pow K) → Pow K := fun s => ⟨fun x =>
    (∃ k a y, s (k, a) ∧ a y ∧ x = R.pr (R.nu (num 0)) (R.pr k y)) ∨
      ∃ k a, s (k, a) ∧ x = R.pr (R.nu (num 1)) k, by df⟩
  have h0 : ∀ s k y, f s (R.pr (R.nu (num 0)) (R.pr k y)) ↔ ∃ a, s (k, a) ∧ a y := by
    intro s k y
    constructor
    · rintro (⟨k', a, y', h, h', e⟩ | ⟨k', a, h, e⟩)
      · obtain ⟨rfl, rfl⟩ := R.pr_inj (R.pr_inj e).2; exact ⟨a, h, h'⟩
      · exact absurd (num_inj (R.nu_inj (R.pr_inj e).1)) (by decide)
    · rintro ⟨a, h, h'⟩; exact .inl ⟨k, a, y, h, h', rfl⟩
  have h1 : ∀ s k, f s (R.pr (R.nu (num 1)) k) ↔ ∃ a, s (k, a) := by
    intro s k
    constructor
    · rintro (⟨k', a, y', h, h', e⟩ | ⟨k', a, h, e⟩)
      · exact absurd (num_inj (R.nu_inj (R.pr_inj e).1)) (by decide)
      · obtain rfl := (R.pr_inj e).2; exact ⟨a, h⟩
    · rintro ⟨a, h⟩; exact .inr ⟨k, a, h, rfl⟩
  refine ⟨f, by dsimp only [f]; df, fun s t hs ht e => ?_⟩
  have key : ∀ s t : Pow (K × Pow K), (∀ k a b, s (k, a) → s (k, b) → a = b) →
      (∀ k a b, t (k, a) → t (k, b) → a = b) → f s = f t → ∀ k a, s (k, a) → t (k, a) := by
    intro s t hs ht e k a h
    obtain ⟨b, hb⟩ := (h1 t k).mp (e ▸ (h1 s k).mpr ⟨a, h⟩)
    have : a = b := Pow.ext fun y => by
      constructor
      · intro hy
        obtain ⟨c, hc, hy⟩ := (h0 t k y).mp (e ▸ (h0 s k y).mpr ⟨a, h, hy⟩)
        exact ht _ _ _ hc hb ▸ hy
      · intro hy
        obtain ⟨c, hc, hy⟩ := (h0 s k y).mp (e ▸ (h0 t k y).mpr ⟨b, hb, hy⟩)
        exact hs _ _ _ hc h ▸ hy
    exact this ▸ hb
  exact Pow.ext fun ⟨k, a⟩ => ⟨key s t hs ht e k a, key t s ht hs e.symm k a⟩
end
end ExactMac.Internal
