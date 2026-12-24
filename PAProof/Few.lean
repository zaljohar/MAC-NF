import PAProof.Quot
import PAProof.Truth

/-! # Counting inside a model of PA: pigeonhole, finitely many kinds, four numbers -/

namespace PAProof
variable [G : Gnd]

theorem php (n : N) : ∀ s, (∀ i ≤ n, get s i < n) → ∃ i j, i < j ∧ j ≤ n ∧ get s i = get s j := by
  classical
  refine ind (P := fun n => ∀ s, (∀ i ≤ n, get s i < n) → ∃ i j, i < j ∧ j ≤ n ∧ get s i = get s j) (by pdf) ?_ ?_ n
  · intro s h; exact absurd (h 0 le_rfl) (not_lt.mpr (zero_le' _))
  · intro n ih s h
    by_cases c : ∃ i ≤ n, get s i = get s (n+1)
    · obtain ⟨i, hi, e⟩ := c; exact ⟨i, n+1, lt_succ.mpr hi, le_rfl, e⟩
    push_neg at c
    obtain ⟨t, ht⟩ := code_ex (f := fun i => if get s i = n then get s (n+1) else get s i) (by pdf) (n+1)
    have up : ∀ i ≤ n, i ≤ n + 1 := fun i hi => hi.trans (lt_succ.mpr le_rfl).le
    obtain ⟨i, j, h1, h2, h3⟩ := ih t fun i hi => by
      rw [ht i (lt_succ.mpr hi)]
      split
      · rename_i e
        exact lt_of_le_of_ne (lt_succ.mp (h _ le_rfl)) fun e' => c i hi (e.trans e'.symm)
      · rename_i e
        exact lt_of_le_of_ne (lt_succ.mp (h i (up i hi))) e
    refine ⟨i, j, h1, up j h2, ?_⟩
    rw [ht i (lt_succ.mpr (h1.le.trans h2)), ht j (lt_succ.mpr h2)] at h3
    split at h3 <;> split at h3
    · rename_i a b; rw [a, b]
    · exact (c j h2 h3.symm).elim
    · exact (c i (h1.le.trans h2) h3).elim
    · exact h3

theorem mask (b : N) : ∃ B, ∀ s, ∃ m < B, ∀ x < b, (get m x = 1 ↔ get s x = 1) := by
  classical
  refine ind (P := fun b => ∃ B, ∀ s, ∃ m < B, ∀ x < b, (get m x = 1 ↔ get s x = 1)) (by pdf) ?_ ?_ b
  · exact ⟨1, fun s => ⟨0, by have := lt_succ.mpr (le_refl (0:N)); rwa [zero_add] at this,
      fun x h => absurd h (not_lt.mpr (zero_le' x))⟩⟩
  · rintro b ⟨B, h⟩
    obtain ⟨C, hC⟩ := bounded (f := fun m => ext m b 1 + ext m b 0) (by pdf) B
    refine ⟨C, fun s => ?_⟩
    obtain ⟨m, hm, k⟩ := h s
    have one : (1 : N) ≠ 0 := fun e => S_ne 0 (by rw [S_eq, zero_add]; exact e)
    refine ⟨ext m b (if get s b = 1 then 1 else 0), ?_, fun x hx => ?_⟩
    · split
      · exact lt_of_le_of_lt (le_def.mpr ⟨ext m b 0, rfl⟩) (hC m hm)
      · exact lt_of_le_of_lt (le_def.mpr ⟨ext m b 1, by ring⟩) (hC m hm)
    · rcases (lt_succ.mp hx).lt_or_eq with l | rfl
      · rw [ext_lt l]; exact k x l
      · rw [ext_top]; split
        · rename_i e; simp [e]
        · rename_i e; exact iff_of_false one.symm e
/-- A bound for the number of subsets of the numbers below b. -/
noncomputable def mb (b : N) : N := mu fun B => ∀ s, ∃ m < B, ∀ x < b, (get m x = 1 ↔ get s x = 1)
@[pdf] theorem Df.mb' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => mb (f x) := by
  refine Df.comp (g := mb) ?_ h
  unfold mb; exact Df.mu (by pdf) mask
theorem mb_spec (b s : N) : ∃ m < mb b, ∀ x < b, (get m x = 1 ↔ get s x = 1) := by
  obtain ⟨B, h⟩ := mask b
  exact (mu_spec (P := fun B => ∀ s, ∃ m < B, ∀ x < b, (get m x = 1 ↔ get s x = 1)) (by pdf) h).1 s

section
variable {X : Type} [Cd X]
/-- Two of the first mb b + 1 members of a sequence agree on b given properties. -/
theorem agree (b : N) {P : X → N → Prop} (dP : Dp fun p : X × N => P p.1 p.2) {s : N → X} (ds : Df s) :
    ∃ i j, i < j ∧ j ≤ mb b ∧ ∀ x < b, (P (s i) x ↔ P (s j) x) := by
  classical
  have one : (1 : N) ≠ 0 := fun e => S_ne 0 (by rw [S_eq, zero_add]; exact e)
  obtain ⟨f, df, hf⟩ := skolem (X := X) (A := N) (R := fun c m => m < mb b ∧ ∀ x < b, (get m x = 1 ↔ P c x)) (by pdf) fun c => by
    obtain ⟨s, hs⟩ := code_ex (f := fun x => if P c x then 1 else 0) (.ite (dP.slice c) (.const _) (.const _)) b
    obtain ⟨m, hm, h⟩ := mb_spec b s
    refine ⟨m, hm, fun x hx => (h x hx).trans ?_⟩
    rw [hs x hx]; split
    · rename_i h; exact iff_of_true rfl h
    · rename_i h; exact iff_of_false one.symm h
  obtain ⟨t, ht⟩ := code_ex (f := fun i => f (s i)) (by pdf) (mb b + 1)
  obtain ⟨i, j, h1, h2, h3⟩ := php (mb b) t fun i hi => by rw [ht i (lt_succ.mpr hi)]; exact (hf _).1
  rw [ht i (lt_succ.mpr (h1.le.trans h2)), ht j (lt_succ.mpr h2)] at h3
  exact ⟨i, j, h1, h2, fun x hx => ((hf (s i)).2 x hx).symm.trans (h3 ▸ (hf (s j)).2 x hx)⟩

/-- Among any n+1 objects that are Ok, two are related. -/
def Few (Ok : X → Prop) (R : X → X → Prop) (x0 : X) (n : N) : Prop :=
  ∀ s, (∀ j ≤ n, Ok (at0 x0 (get s j))) → ∃ i j, i < j ∧ j ≤ n ∧ R (at0 x0 (get s i)) (at0 x0 (get s j))
theorem dSq (x0 : X) (s : N) : Df fun j => at0 x0 (get s j) := by have := Df.at0 x0; pdf
theorem few_of {Ok : X → Prop} {R : X → X → Prop} {x0 : X} {b : N} {P : X → N → Prop} (dP : Dp fun p : X × N => P p.1 p.2)
    (h : ∀ c c', Ok c → Ok c' → (∀ x < b, (P c x ↔ P c' x)) → R c c') : Few Ok R x0 (mb b) := by
  intro s hs
  obtain ⟨i, j, h1, h2, h3⟩ := agree b dP (dSq x0 s)
  exact ⟨i, j, h1, h2, h _ _ (hs i (h1.le.trans h2)) (hs j h2) h3⟩
/-- Finitely many representatives. -/
theorem reps {Ok : X → Prop} {R : X → X → Prop} (dO : Dp Ok) (dR : Dp fun p : X × X => R p.1 p.2) {x0 : X} {n : N}
    (h : Few Ok R x0 n) : ∃ m ρ, m ≤ n ∧ (Df (ρ : N → X)) ∧ (∀ x < m, Ok (ρ x)) ∧ ∀ c, Ok c → ∃ x < m, R (ρ x) c := by
  have d0 := Df.at0 x0
  let q : N → N → Prop := fun k s => (∀ j < k, Ok (at0 x0 (get s j))) ∧
    ∀ j < k, ∀ i < j, ¬ R (at0 x0 (get s i)) (at0 x0 (get s j))
  have dq : Dp fun k => ¬ ∃ s, q k s := by dsimp only [q]; pdf
  have top : ¬ ∃ s, q (n+1) s := by
    rintro ⟨s, h1, h2⟩
    obtain ⟨i, j, k1, k2, k3⟩ := h s fun j hj => h1 j (lt_succ.mpr hj)
    exact h2 j (lt_succ.mpr k2) i k1 k3
  obtain ⟨m, hm, low⟩ := least dq top
  rcases cases m with rfl | ⟨m, rfl⟩
  · exact (hm ⟨0, fun j hj => absurd hj (not_lt.mpr (zero_le' j)), fun j hj => absurd hj (not_lt.mpr (zero_le' j))⟩).elim
  obtain ⟨s, h1, h2⟩ := not_not.mp (low m (lt_succ.mpr le_rfl))
  refine ⟨m, fun j => at0 x0 (get s j), ?_, dSq x0 s, h1, fun c hc => ?_⟩
  · exact not_lt.mp fun l => low (n+1) (add_lt_add_left l 1) top
  · by_contra no
    push_neg at no
    refine hm ⟨ext s m (cd c), fun j hj => ?_, fun j hj i hi => ?_⟩
    · rcases (lt_succ.mp hj).lt_or_eq with l | rfl
      · rw [ext_lt l]; exact h1 j l
      · rw [ext_top, at0_el]; exact hc
    · rcases (lt_succ.mp hj).lt_or_eq with l | rfl
      · rw [ext_lt l, ext_lt (hi.trans l)]; exact h2 j l i hi
      · rw [ext_top, at0_el, ext_lt hi]; exact no i hi
end

/-- Four numbers a < b < c < d such that (a,b,c) and (b,c,d) have a common colour. -/
theorem four (C : N) {T : N × N × N → N → Prop} (dT : Dp fun p : (N × N × N) × N => T p.1 p.2)
    (h : ∀ p, ∃ x < C, T p x) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ d ≤ mb (mb C) ∧ ∃ x, T (a, b, c) x ∧ T (b, c, d) x := by
  let n := mb (mb C)
  let H : N × N → N → Prop := fun p x => ∃ l, p.2 < l ∧ l ≤ n ∧ T (p.1, p.2, l) x
  have dH : Dp fun p : (N × N) × N => H p.1 p.2 := by
    dsimp only [H]
    refine Dp.ex (P := fun (p : (N × N) × N) l => _) (.and (by pdf) (.and (by pdf) ?_))
    exact dT.comp (f := fun p : ((N × N) × N) × N => ((p.1.1.1, p.1.1.2, p.2), p.1.2)) (by pdf)
  let Q : N × N → N × N → Prop := fun p q => ∀ x < C, (H p x ↔ H q x)
  have dQ : Dp fun p : (N × N) × (N × N) => Q p.1 p.2 := by dsimp only [Q]; pdf
  have few : Few (fun _ => True) Q (0, 0) (mb C) := few_of (P := H) dH fun c c' _ _ h => h
  obtain ⟨m, ρ, hm, dρ, _, hρ⟩ := reps (.const _) dQ few
  let P : N → N → Prop := fun i y => y < m ∧ ∃ k, i < k ∧ k ≤ n ∧ Q (ρ y) (i, k)
  have dP : Dp fun p : N × N => P p.1 p.2 := by dsimp only [P]; pdf
  obtain ⟨a, b, ab, bn, ag⟩ := agree (mb C) dP (s := fun i => i) (by pdf)
  obtain ⟨y, hy, k1⟩ := hρ (a, b) trivial
  obtain ⟨_, c, bc, cn, k2⟩ := (ag y (hy.trans_le hm)).mp ⟨hy, b, ab, bn, k1⟩
  obtain ⟨x, hx, t⟩ := h (a, b, c)
  obtain ⟨d, cd, dn, t'⟩ := (k2 x hx).mp ((k1 x hx).mpr ⟨c, bc, cn, t⟩)
  exact ⟨a, b, c, d, ab, bc, cd, dn, x, t, t'⟩
end PAProof
