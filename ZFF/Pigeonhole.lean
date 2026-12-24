import Std

/-!
Finite tests on two consecutive windows of length three.
The proof uses two applications of the operation taking the set of possible
future colours. It does not require an infinite homogeneous sequence.
-/

namespace ZFF

universe u
variable {α : Type u}

/-- A palette with finitely many colours. Repeated entries are harmless. -/
def FiniteCover (α : Type u) : Prop :=
  ∃ l : List α, ∀ a : α, a ∈ l

private theorem restrictionTable (l : List α) :
    ∃ qs : List (α → Prop), ∀ p : α → Prop, ∃ q : α → Prop,
      q ∈ qs ∧ ∀ x : α, x ∈ l → (q x ↔ p x) := by
  induction l with
  | nil =>
    refine ⟨[fun _ => False], ?_⟩
    intro p
    refine ⟨fun _ => False, by simp, ?_⟩
    intro x hx
    cases hx
  | cons a l ih =>
    obtain ⟨qs, hqs⟩ := ih
    let yes : (α → Prop) → α → Prop := fun q x => x = a ∨ q x
    let no : (α → Prop) → α → Prop := fun q x => x ≠ a ∧ q x
    refine ⟨qs.map yes ++ qs.map no, ?_⟩
    intro p
    obtain ⟨q, hq, hagree⟩ := hqs p
    by_cases ha : p a
    · refine ⟨yes q, List.mem_append.mpr (.inl (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
      intro x hx
      by_cases he : x = a
      · subst x
        simp [yes, ha]
      · have ht := (List.mem_cons.mp hx).resolve_left he
        simpa [yes, he] using hagree x ht
    · refine ⟨no q, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨q, hq, rfl⟩)), ?_⟩
      intro x hx
      by_cases he : x = a
      · subst x
        simp [no, ha]
      · have ht := (List.mem_cons.mp hx).resolve_left he
        simpa [no, he] using hagree x ht

/-- The predicates over a finite palette also form a finite palette. -/
theorem FiniteCover.predicates (h : FiniteCover α) : FiniteCover (α → Prop) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨qs, hqs⟩ := restrictionTable l
  refine ⟨qs, ?_⟩
  intro p
  obtain ⟨q, hq, hagree⟩ := hqs p
  have e : q = p := funext fun x => propext (hagree x (hl x))
  exact e ▸ hq

private theorem listRepeat (l : List α) (f : Nat → α) (h : ∀ i, f i ∈ l) :
    ∃ i j : Nat, i < j ∧ f i = f j := by
  induction l generalizing f with
  | nil => have h0 := h 0; cases h0
  | cons x l ih =>
    by_cases occurs : ∃ i, f i = x
    · obtain ⟨i, hi⟩ := occurs
      by_cases later : ∃ j, i < j ∧ f j = x
      · obtain ⟨j, hij, hj⟩ := later
        exact ⟨i, j, hij, hi.trans hj.symm⟩
      · have htail : ∀ k : Nat, f (i + 1 + k) ∈ l := by
          intro k
          apply (List.mem_cons.mp (h (i + 1 + k))).resolve_left
          intro hk
          exact later ⟨i + 1 + k, by omega, hk⟩
        obtain ⟨k, m, hkm, heq⟩ := ih (fun k => f (i + 1 + k)) htail
        exact ⟨i + 1 + k, i + 1 + m, by omega, heq⟩
    · apply ih f
      intro i
      exact (List.mem_cons.mp (h i)).resolve_left fun hi => occurs ⟨i, hi⟩

theorem adjacentPairs (h : FiniteCover α) (f : Nat → Nat → α) :
    ∃ a b c : Nat, a < b ∧ b < c ∧ f a b = f b c := by
  let row : Nat → α → Prop := fun a v => ∃ b, a < b ∧ f a b = v
  obtain ⟨l, hl⟩ := h.predicates
  obtain ⟨a, b, hab, heq⟩ := listRepeat l row (fun i => hl (row i))
  have w : row a (f a b) := ⟨b, hab, rfl⟩
  have v : row b (f a b) := (congrFun heq (f a b)).mp w
  obtain ⟨c, hbc, hc⟩ := v
  exact ⟨a, b, c, hab, hbc, hc.symm⟩

/-- Only strictly increasing triples are used in the proof. -/
theorem adjacentTriples (h : FiniteCover α) (f : Nat → Nat → Nat → α) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ f a b c = f b c d := by
  let row : Nat → Nat → α → Prop := fun a b v => ∃ c, b < c ∧ f a b c = v
  obtain ⟨a, b, c, hab, hbc, heq⟩ := adjacentPairs h.predicates row
  have w : row a b (f a b c) := ⟨c, hbc, rfl⟩
  have v : row b c (f a b c) := (congrFun heq (f a b c)).mp w
  obtain ⟨d, hcd, hd⟩ := v
  exact ⟨a, b, c, d, hab, hbc, hcd, hd.symm⟩

theorem adjacentTruthVectors {n : Nat} (f : Nat → Nat → Nat → Fin n → Prop) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧ ∀ i, f a b c i ↔ f b c d i := by
  have h : FiniteCover (Fin n) := ⟨List.finRange n, List.mem_finRange⟩
  obtain ⟨a, b, c, d, hab, hbc, hcd, heq⟩ := adjacentTriples h.predicates f
  exact ⟨a, b, c, d, hab, hbc, hcd, fun i => Iff.of_eq (congrFun heq i)⟩

/-- A single quadruple works simultaneously for all the specified tests. -/
theorem adjacentTests (tests : List α) (f : Nat → Nat → Nat → α → Prop) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧
      ∀ t : α, t ∈ tests → (f a b c t ↔ f b c d t) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, agree⟩ :=
    adjacentTruthVectors (n := tests.length) (fun i j k r => f i j k (tests.get r))
  refine ⟨a, b, c, d, hab, hbc, hcd, ?_⟩
  intro t ht
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ht
  rw [← ei]
  exact agree ⟨i, hi⟩

end ZFF
