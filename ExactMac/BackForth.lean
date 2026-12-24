import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Common

/-!
# Unary comparison of two countable families of sets

A family contains the singletons, is closed under complement and binary
intersection, and each of its infinite members splits into two infinite
members. Two countable families of this kind, on infinite sets of points,
are isomorphic. A point is handled as its singleton, so there is one kind
of move. This is the infinite form of the finite cell game: at each stage
corresponding cells have the same extended cardinality.
-/

namespace ExactMac.BackForth
open Set

structure Algebra {X : Type*} (B : Set (Set X)) : Prop where
  univ : Set.univ ∈ B
  compl : ∀ a ∈ B, aᶜ ∈ B
  inter : ∀ a ∈ B, ∀ b ∈ B, a ∩ b ∈ B
  single : ∀ x, {x} ∈ B
  split : ∀ a ∈ B, a.Infinite → ∃ d ∈ B, d ⊆ a ∧ d.Infinite ∧ (a \ d).Infinite

variable {X Y : Type*} {B : Set (Set X)} {C : Set (Set Y)}

namespace Algebra

theorem diff (h : Algebra B) {a b : Set X} (ha : a ∈ B) (hb : b ∈ B) : a \ b ∈ B := by
  rw [diff_eq]; exact h.inter _ ha _ (h.compl _ hb)

theorem union (h : Algebra B) {a b : Set X} (ha : a ∈ B) (hb : b ∈ B) : a ∪ b ∈ B := by
  have := h.compl _ (h.inter _ (h.compl _ ha) _ (h.compl _ hb))
  rwa [compl_inter, compl_compl, compl_compl] at this

theorem finite (h : Algebra B) {a : Set X} (ha : a.Finite) : a ∈ B := by
  induction a, ha using Set.Finite.induction_on with
  | empty => simpa using h.compl _ h.univ
  | insert _ _ ih => rw [insert_eq]; exact h.union (h.single _) ih

/-- Reproduce one cut of a cell. -/
theorem cut (h : Algebra C) {q : Set Y} (hq : q ∈ C) (p a : Set X)
    (e : p.encard = q.encard) :
    ∃ c ∈ C, c ⊆ q ∧ (p ∩ a).encard = (q ∩ c).encard ∧
      (p \ a).encard = (q \ c).encard := by
  have hp := encard_diff_add_encard_inter p a
  by_cases f : (p ∩ a).Finite
  · obtain ⟨c, hc, ec⟩ := exists_subset_encard_eq
      (show (p ∩ a).encard ≤ q.encard from e ▸ encard_le_encard inter_subset_left)
    have cf : c.Finite := by
      rw [← encard_lt_top_iff] at f ⊢; rwa [ec]
    refine ⟨c, h.finite cf, hc, ?_, ?_⟩
    · rw [inter_eq_right.mpr hc, ec]
    · have hh := encard_diff_add_encard_of_subset hc
      rw [ec, ← e, ← hp] at hh
      exact ((ENat.add_left_injective_of_ne_top (encard_ne_top_iff.mpr f)) hh).symm
  · by_cases g : (p \ a).Finite
    · obtain ⟨c, hc, ec⟩ := exists_subset_encard_eq
        (show (p \ a).encard ≤ q.encard from e ▸ encard_le_encard diff_subset)
      have cf : c.Finite := by
        rw [← encard_lt_top_iff] at g ⊢; rwa [ec]
      refine ⟨q \ c, h.diff hq (h.finite cf), diff_subset, ?_, ?_⟩
      · have hh := encard_diff_add_encard_of_subset hc
        rw [ec, ← e, ← hp, add_comm] at hh
        rw [inter_eq_right.mpr diff_subset]
        exact ((ENat.add_right_injective_of_ne_top (encard_ne_top_iff.mpr g)) hh).symm
      · rw [diff_diff_cancel_left hc, ec]
    · have hi : q.Infinite := by
        rw [← encard_eq_top_iff, ← e, encard_eq_top_iff]
        exact fun k => f (k.subset inter_subset_left)
      obtain ⟨c, hc, sub, i, j⟩ := h.split q hq hi
      refine ⟨c, hc, sub, ?_, ?_⟩
      · rw [inter_eq_right.mpr sub, encard_eq_top_iff.mpr i, encard_eq_top_iff.mpr f]
      · rw [encard_eq_top_iff.mpr j, encard_eq_top_iff.mpr g]

end Algebra

/-- All cells of the two lists, inside p and q, have equal cardinality. -/
def Agree : List (Set X × Set Y) → Set X → Set Y → Prop
  | [], p, q => p.encard = q.encard
  | (a, c) :: l, p, q => Agree l (p ∩ a) (q ∩ c) ∧ Agree l (p \ a) (q \ c)

theorem Agree.total : ∀ {l : List (Set X × Set Y)} {p q}, Agree l p q → p.encard = q.encard
  | [], _, _, h => h
  | (a, c) :: l, p, q, h => by
    rw [← encard_diff_add_encard_inter p a, ← encard_diff_add_encard_inter q c,
      h.1.total, h.2.total]

section
variable {Z : Type*} (p a b : Set Z)
private theorem r0 : p ∩ a ∩ b = p ∩ b ∩ a := inter_right_comm p a b
private theorem r1 : (p ∩ a) \ b = (p \ b) ∩ a := by ext; simp; tauto
private theorem r2 : (p \ a) \ b = (p \ b) \ a := by ext; simp; tauto
private theorem z1 : (p ∩ a) \ a = ∅ := by ext; simp
private theorem z2 : (p \ a) ∩ a = ∅ := by ext; simp
end

theorem Agree.empty : ∀ {l : List (Set X × Set Y)}, Agree l ∅ ∅
  | [] => by simp [Agree]
  | _ :: l => ⟨by simpa using Agree.empty (l := l), by simpa using Agree.empty (l := l)⟩

theorem Agree.one : ∀ {l : List (Set X × Set Y)} {p q}, Agree l p q → ∀ {a c}, (a, c) ∈ l →
    Agree l (p ∩ a) (q ∩ c) ∧ Agree l (p \ a) (q \ c)
  | (a', c') :: l, p, q, h, a, c, m => by
    rcases List.mem_cons.mp m with m | m
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj m
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [inter_assoc] using h.1
      · rw [z1, z1]; exact .empty
      · rw [z2, z2]; exact .empty
      · simpa [diff_diff] using h.2
    · have h1 := h.1.one m
      have h2 := h.2.one m
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [r0 p, r0 q]; exact h1.1
      · rw [r1 p, r1 q]; exact h2.1
      · rw [← r1 p, ← r1 q]; exact h1.2
      · rw [r2 p, r2 q]; exact h2.2

theorem Agree.symm : ∀ {l : List (Set X × Set Y)} {p q}, Agree l p q →
    Agree (l.map Prod.swap) q p
  | [], _, _, h => Eq.symm h
  | _ :: _, _, _, h => ⟨h.1.symm, h.2.symm⟩

/-- Only the part of the last reply inside q matters. -/
theorem Agree.last_congr : ∀ {l : List (Set X × Set Y)} {p q a c c'},
    q ∩ c = q ∩ c' → Agree (l ++ [(a, c)]) p q → Agree (l ++ [(a, c')]) p q
  | [], p, q, a, c, c', e, h => by
    have e' : q \ c = q \ c' := by rw [← diff_inter_self_eq_diff, inter_comm, e, inter_comm,
      diff_inter_self_eq_diff]
    change _ ∧ _ at h ⊢
    simpa only [Agree, e, e'] using h
  | (a', b') :: l, p, q, a, c, c', e, h => by
    refine ⟨h.1.last_congr ?_, h.2.last_congr ?_⟩
    · rw [inter_right_comm, e, inter_right_comm]
    · rw [← r1, ← r1, e]

/-- One move, with the request on the X side. -/
theorem Agree.reply (h : Algebra C) : ∀ {l : List (Set X × Set Y)}, (∀ z ∈ l, z.2 ∈ C) →
    ∀ {p q}, q ∈ C → Agree l p q → ∀ a, ∃ c ∈ C, c ⊆ q ∧ Agree (l ++ [(a, c)]) p q
  | [], _, p, q, hq, e, a => by
    obtain ⟨c, hc, sub, i, j⟩ := h.cut hq p a e
    exact ⟨c, hc, sub, i, j⟩
  | (a', c') :: l, hl, p, q, hq, e, a => by
    have hc' : c' ∈ C := hl _ (List.mem_cons_self ..)
    have hl' : ∀ z ∈ l, z.2 ∈ C := fun z m => hl z (List.mem_cons_of_mem _ m)
    obtain ⟨c1, h1, s1, g1⟩ := e.1.reply h hl' (h.inter _ hq _ hc') a
    obtain ⟨c2, h2, s2, g2⟩ := e.2.reply h hl' (h.diff hq hc') a
    refine ⟨c1 ∪ c2, h.union h1 h2,
      union_subset (s1.trans inter_subset_left) (s2.trans diff_subset),
      g1.last_congr ?_, g2.last_congr ?_⟩
    · ext z; have := @s1 z; have := @s2 z; simp at *; tauto
    · ext z; have := @s1 z; have := @s2 z; simp at *; tauto

theorem Agree.reply' (h : Algebra B) {l : List (Set X × Set Y)} (hl : ∀ z ∈ l, z.1 ∈ B)
    {p q} (hp : p ∈ B) (e : Agree l p q) (c : Set Y) :
    ∃ a ∈ B, Agree (l ++ [(a, c)]) p q := by
  obtain ⟨a, ha, -, g⟩ := e.symm.reply h
    (by intro z m; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp m; exact hl w hw) hp c
  refine ⟨a, ha, ?_⟩
  have := g.symm
  simpa [List.map_append, Function.comp_def] using this

/-- Compatible positions. -/
def Pos (B : Set (Set X)) (C : Set (Set Y)) : Type _ :=
  {l : List (Set X × Set Y) // (∀ z ∈ l, z.1 ∈ B ∧ z.2 ∈ C) ∧ Agree l univ univ}

theorem Pos.step (hB : Algebra B) (hC : Algebra C) (s : Pos B C) {a : Set X} {c : Set Y}
    (ha : a ∈ B) (hc : c ∈ C) : ∃ t : Pos B C, (∀ z ∈ s.1, z ∈ t.1) ∧
      (∃ d, (a, d) ∈ t.1) ∧ ∃ b, (b, c) ∈ t.1 := by
  obtain ⟨d, hd, -, g⟩ := s.2.2.reply hC (fun z m => (s.2.1 z m).2) hC.univ a
  have hl : ∀ z ∈ s.1 ++ [(a, d)], z.1 ∈ B ∧ z.2 ∈ C := by
    intro z m
    rcases List.mem_append.mp m with m | m
    · exact s.2.1 z m
    · rw [List.mem_singleton.mp m]; exact ⟨ha, hd⟩
  obtain ⟨b, hb, g'⟩ := g.reply' hB (fun z m => (hl z m).1) hB.univ c
  refine ⟨⟨(s.1 ++ [(a, d)]) ++ [(b, c)], ?_, g'⟩, ?_, ⟨d, ?_⟩, ⟨b, ?_⟩⟩
  · intro z m
    rcases List.mem_append.mp m with m | m
    · exact hl z m
    · rw [List.mem_singleton.mp m]; exact ⟨hb, hc⟩
  · intro z m; simp [m]
  · simp
  · simp

/-- The two families are isomorphic, on points and on sets simultaneously. -/
theorem iso [Infinite X] [Infinite Y] (hB : Algebra B) (hC : Algebra C)
    (cB : B.Countable) (cC : C.Countable) :
    ∃ (u : X ≃ Y) (v : B ≃ C), ∀ x (b : B), x ∈ b.1 ↔ u x ∈ (v b).1 := by
  classical
  obtain ⟨eB, hB'⟩ := cB.exists_eq_range ⟨_, hB.univ⟩
  obtain ⟨eC, hC'⟩ := cC.exists_eq_range ⟨_, hC.univ⟩
  have mB : ∀ n, eB n ∈ B := fun n => hB' ▸ mem_range_self n
  have mC : ∀ n, eC n ∈ C := fun n => hC' ▸ mem_range_self n
  choose next keep left right using fun (s : Pos B C) n => s.step hB hC (mB n) (mC n)
  let start : Pos B C := ⟨[], by simp, by
    change (univ : Set X).encard = (univ : Set Y).encard
    rw [encard_eq_top_iff.mpr infinite_univ, encard_eq_top_iff.mpr infinite_univ]⟩
  let run : ℕ → Pos B C := fun n => Nat.rec start (fun n s => next s n) n
  have mono : ∀ {m n}, m ≤ n → ∀ z ∈ (run m).1, z ∈ (run n).1 := by
    intro m n h
    induction h with
    | refl => exact fun _ h => h
    | step _ ih => exact fun z hz => keep _ _ z (ih z hz)
  let R : Set X → Set Y → Prop := fun a c => ∃ n, (a, c) ∈ (run n).1
  have sizes : ∀ {a c a' c'}, R a c → R a' c' → (a \ a').encard = (c \ c').encard := by
    rintro a c a' c' ⟨m, hm⟩ ⟨n, hn⟩
    have hm := mono (le_max_left m n) _ hm
    have hn := mono (le_max_right m n) _ hn
    have := (((run (max m n)).2.2.one hm).1.one hn).2.total
    simpa using this
  have size : ∀ {a c}, R a c → a.encard = c.encard := by
    rintro a c ⟨n, hn⟩
    simpa using ((run n).2.2.one hn).1.total
  have sub : ∀ {a c a' c'}, R a c → R a' c' → (a ⊆ a' ↔ c ⊆ c') := by
    intro a c a' c' h h'
    rw [← diff_eq_empty, ← diff_eq_empty, ← encard_eq_zero, ← encard_eq_zero, sizes h h']
  have eqv : ∀ {a c a' c'}, R a c → R a' c' → (a = a' ↔ c = c') := by
    intro a c a' c' h h'
    rw [Subset.antisymm_iff, Subset.antisymm_iff, sub h h', sub h' h]
  have mR : ∀ {a c}, R a c → a ∈ B ∧ c ∈ C := by
    rintro a c ⟨n, hn⟩; exact (run n).2.1 _ hn
  have fwd : ∀ b : B, ∃ c : C, R b.1 c.1 := by
    rintro ⟨b, hb⟩
    rw [hB'] at hb; obtain ⟨n, rfl⟩ := hb
    obtain ⟨d, hd⟩ := left (run n) n
    have r : R (eB n) d := ⟨n + 1, hd⟩
    exact ⟨⟨d, (mR r).2⟩, r⟩
  have bwd : ∀ c : C, ∃ b : B, R b.1 c.1 := by
    rintro ⟨c, hc⟩
    rw [hC'] at hc; obtain ⟨n, rfl⟩ := hc
    obtain ⟨d, hd⟩ := right (run n) n
    have r : R d (eC n) := ⟨n + 1, hd⟩
    exact ⟨⟨d, (mR r).1⟩, r⟩
  choose f hf using fwd
  choose g hg using bwd
  let v : B ≃ C := ⟨f, g, fun b => Subtype.ext ((eqv (hg _) (hf b)).mpr rfl),
    fun c => Subtype.ext ((eqv (hf _) (hg c)).mp rfl)⟩
  have pt : ∀ x, ∃ y, (f ⟨{x}, hB.single x⟩).1 = {y} := fun x => by
    rw [← encard_eq_one, ← size (hf ⟨{x}, hB.single x⟩), encard_singleton]
  have pt' : ∀ y, ∃ x, (g ⟨{y}, hC.single y⟩).1 = {x} := fun y => by
    rw [← encard_eq_one, size (hg ⟨{y}, hC.single y⟩), encard_singleton]
  choose u hu using pt
  choose w hw using pt'
  have key : ∀ x (b : B), x ∈ b.1 ↔ u x ∈ (f b).1 := by
    intro x b
    have := sub (hf ⟨{x}, hB.single x⟩) (hf b)
    rw [hu, singleton_subset_iff, singleton_subset_iff] at this
    exact this
  have wu : ∀ x, w (u x) = x := by
    intro x
    have h1 := hf ⟨{x}, hB.single x⟩
    have h2 := hg ⟨{u x}, hC.single _⟩
    rw [hu] at h1; rw [hw] at h2
    exact singleton_injective ((eqv h2 h1).mpr rfl)
  have uw : ∀ y, u (w y) = y := by
    intro y
    have h1 := hf ⟨{w y}, hB.single _⟩
    have h2 := hg ⟨{y}, hC.single y⟩
    rw [hu] at h1; rw [hw] at h2
    exact singleton_injective ((eqv h1 h2).mp rfl)
  exact ⟨⟨u, w, wu, uw⟩, v, key⟩

end ExactMac.BackForth
