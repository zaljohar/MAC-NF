import ZFF.Alphabet
import ZFF.Palette
import ZFF.Concrete

/-! Concrete codes for the ordered diagrams of a ray region. The old tag
embeds at level b since a<b. Only colours present in the region are needed. -/

namespace ZFF.Ray
open ZFF.Graph

private theorem map_word_inj {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l r h
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons => contradiction
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      obtain ⟨ab, lr⟩ := List.cons.inj h
      rw [hf ab, ih lr]

private noncomputable def truthNumber (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

private theorem truthNumber_inj : Function.Injective truthNumber := by
  intro p q e
  apply propext
  by_cases hp : p <;> by_cases hq : q <;> simp [truthNumber, hp, hq] at e ⊢

private noncomputable def twoBits {b : Nat} (q : Prop × Prop) : I b :=
  join (natCode (truthNumber q.1)) (natCode (truthNumber q.2))

private theorem twoBits_inj {b : Nat} : Function.Injective (twoBits (b := b)) := by
  intro x y e
  obtain ⟨a, c⟩ := join_inj e
  exact Prod.ext (truthNumber_inj (natCode_inj a)) (truthNumber_inj (natCode_inj c))

private noncomputable def packRow {b : Nat} (r : I b × List (Prop × Prop)) : I b :=
  join r.1 (word (r.2.map twoBits))

private theorem packRow_inj {b : Nat} : Function.Injective (packRow (b := b)) := by
  intro x y e
  obtain ⟨a, c⟩ := join_inj e
  exact Prod.ext a (map_word_inj twoBits_inj (word_inj c))

noncomputable def diagramIndex {a b : Nat} (h : a < b) (d : AlphabetIndex (I a) (I b)) : I b :=
  join (promoteSet h d.1)
    (join (word (d.2.1.map natCode)) (word (d.2.2.map packRow)))

theorem diagramIndex_inj {a b : Nat} (h : a < b) :
    Function.Injective (diagramIndex h) := by
  intro x y e
  obtain ⟨tag, rest⟩ := join_inj e
  obtain ⟨lens, rows⟩ := join_inj rest
  exact Prod.ext (promoteSet_inj h tag) (Prod.ext (map_word_inj natCode_inj (word_inj lens))
    (map_word_inj packRow_inj (word_inj rows)))

theorem region_bound {b : Nat} (h : Nat → Nat) (cut : ∀ i, h i = 0 ↔ i ≤ b)
    (v : Vtx) (hv : region h v) : Bound b (Universal.color v) := by
  intro lt
  apply Nat.pos_of_ne_zero
  intro hz
  unfold region at hv
  rw [hz] at hv
  exact (Nat.not_le_of_lt lt) ((cut _).mp (Nat.eq_zero_of_le_zero hv))

noncomputable def presentation (a b : Nat) (h : Nat → Nat)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) :
    (action a h).Presentation (region h) (I a) (I b) where
  seed := g0
  stable := stable h
  code := fun x => x.val
  injective := fun _ _ he => Subtype.ext he
  valid := fun x => x.property
  equivariant := fun _ _ => rfl
  palette := colorCode
  faithful := fun x y hx hy e =>
    colorCode_inj (region_bound h cut x hx) (region_bound h cut y hy) e

noncomputable def alphabet (a b : Nat) (h : Nat → Nat) (hab : a < b)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) : (action a h).Alphabet (I b) :=
  (presentation a b h cut).reindex (diagramIndex hab) (diagramIndex_inj hab)

end ZFF.Ray
