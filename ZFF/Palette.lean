import Std

/-! A countable collection of iterated power sets supplies the colors
at height zero. Higher vertices carry just a ray and a height. -/
namespace ZFF.Ray

def I : Nat → Type
  | 0 => Nat
  | n+1 => I n → Prop

inductive Color where
  | tip (i : Nat) (t : I i)
  | high (i k : Nat)

def ray : Color → Nat
  | .tip i _ | .high i _ => i

def level : Color → Nat
  | .tip _ _ => 0
  | .high _ k => k+1

def allow (x y : Color) : Prop :=
  ray x = ray y ∧ (level x = level y + 1 ∨ level y = level x + 1)


/-- The visible colours may include every positive level, but their tips
are restricted to rays no greater than the indicated bound. -/
def Bound (b : Nat) (x : Color) : Prop := b < ray x → 0 < level x

private def couple : Nat → Nat → Nat
  | 0, y => 2*y
  | x+1, y => 2 * couple x y + 1

private theorem couple_inj {x y z t : Nat}
    (e : couple x y = couple z t) : x = z ∧ y = t := by
  induction x generalizing z with
  | zero => cases z <;> simp only [couple] at e <;> omega
  | succ x ih =>
    cases z with
    | zero => simp only [couple] at e; omega
    | succ z =>
      simp only [couple] at e
      have k := ih (z := z) (by omega)
      omega

private structure Coding (X : Type) where
  mark : Nat → X
  distinct : Function.Injective mark
  pair : X → X → X
  faithful : ∀ {x y z t}, pair x y = pair z t → x = z ∧ y = t

namespace Coding
variable {X : Type} (c : Coding X)

private def split (p q : X → Prop) (z : X) : Prop :=
  (∃ x, z = c.pair (c.mark 0) x ∧ p x) ∨
  (∃ x, z = c.pair (c.mark 1) x ∧ q x)

private theorem left (p q : X → Prop) (x : X) :
    c.split p q (c.pair (c.mark 0) x) ↔ p x := by
  constructor
  · rintro (⟨y,h,k⟩|⟨y,h,k⟩)
    · exact (c.faithful h).2.symm ▸ k
    · exact False.elim (Nat.zero_ne_one (c.distinct (c.faithful h).1))
  · exact fun h => .inl ⟨x,rfl,h⟩

private theorem right (p q : X → Prop) (x : X) :
    c.split p q (c.pair (c.mark 1) x) ↔ q x := by
  constructor
  · rintro (⟨y,h,k⟩|⟨y,h,k⟩)
    · exact False.elim (Nat.zero_ne_one (c.distinct (c.faithful h).1).symm)
    · exact (c.faithful h).2.symm ▸ k
  · exact fun h => .inr ⟨x,rfl,h⟩

private def power : Coding (X → Prop) where
  mark n x := x = c.mark n
  distinct := by
    intro i j e
    apply c.distinct
    exact Eq.mp (congrFun e (c.mark i)) rfl
  pair := c.split
  faithful := by
    intro p q r s e
    constructor
    · funext x
      apply propext
      rw [← c.left p q x, e, c.left]
    · funext x
      apply propext
      rw [← c.right p q x, e, c.right]
end Coding

private def coding : (b : Nat) → Coding (I b)
  | 0 => ⟨id, fun _ _ e => e, couple, couple_inj⟩
  | b+1 => (coding b).power

variable {b : Nat}

def natCode : Nat → I b := (coding b).mark

theorem natCode_inj : Function.Injective (natCode (b := b)) :=
  (coding b).distinct

def join : I b → I b → I b := (coding b).pair

theorem join_inj {x y z w : I b} (e : join x y = join z w) : x = z ∧ y = w :=
  (coding b).faithful e

def word : List (I b) → I b
  | [] => join (natCode 0) (natCode 0)
  | x::xs => join (natCode 1) (join x (word xs))

theorem word_inj : Function.Injective (word (b := b)) := by
  intro xs ys e
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [word,word] at e
      exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj e).1))
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [word,word] at e
      exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj e).1).symm)
    | cons y ys =>
      rw [word,word] at e
      obtain ⟨rfl,eq⟩ := join_inj (join_inj e).2
      rw [ih eq]

private def transport : (a b : Nat) → I a → I b
  | 0, b => natCode (b := b)
  | _+1, 0 => fun _ => natCode 0
  | a+1, b+1 => fun p x => ∃ y, x = transport a b y ∧ p y

private theorem transport_inj {a b : Nat} (h : a ≤ b) :
    Function.Injective (transport a b) := by
  induction b generalizing a with
  | zero =>
    have : a = 0 := by omega
    subst a
    exact natCode_inj (b := 0)
  | succ b ih =>
    cases a with
    | zero => exact natCode_inj
    | succ a =>
      have inj := ih (a := a) (by omega)
      have test (p : I (a+1)) (x : I a) :
          transport (a+1) (b+1) p (transport a b x) ↔ p x := by
        constructor
        · rintro ⟨y,e,hy⟩
          exact (inj e).symm ▸ hy
        · exact fun hx => ⟨x,rfl,hx⟩
      intro p q e
      funext x
      apply propext
      rw [← test p x,e,test]

def promote {a b : Nat} (_h : a ≤ b) : I a → I b := transport a b

theorem promote_inj {a b : Nat} (h : a ≤ b) : Function.Injective (promote h) :=
  transport_inj h

def promoteSet {a b : Nat} (h : a < b) : (I a → Prop) → I b :=
  promote (a := a+1) (b := b) h

theorem promoteSet_inj {a b : Nat} (h : a < b) : Function.Injective (promoteSet h) :=
  promote_inj (a := a+1) (b := b) h

private def payload (b : Nat) : Color → I b
  | .tip i t => transport i b t
  | .high _ _ => natCode 0

def colorCode (x : Color) : I b :=
  join (natCode (ray x)) (join (natCode (level x)) (payload b x))

theorem colorCode_inj {x y : Color} (hx : Bound b x) (hy : Bound b y)
    (e : colorCode (b := b) x = colorCode y) : x = y := by
  have ri := natCode_inj (join_inj e).1
  have li := natCode_inj (join_inj (join_inj e).2).1
  have pi := (join_inj (join_inj e).2).2
  cases x <;> cases y <;> simp only [Bound,ray,level,payload] at hx hy ri li pi
  · rename_i i t j s
    subst j
    have h : i ≤ b := by omega
    rw [transport_inj h pi]
  · omega
  · omega
  · rw [ri,Nat.succ.inj li]


/-- Labelled binary expressions suffice for finite ordered trees,
including arbitrary finite lists with decorations on their nodes. -/
inductive Expression (b : Nat) where
  | atom (i : I b)
  | fork (label : I b) (left right : Expression b)

def Expression.encode : Expression b → I b
  | .atom i => join (natCode 0) i
  | .fork i x y => join (natCode 1) (join i (join x.encode y.encode))

theorem Expression.encode_inj : Function.Injective (Expression.encode (b := b)) := by
  intro x y h
  induction x generalizing y with
  | atom i =>
    cases y with
    | atom j => exact congrArg Expression.atom (join_inj h).2
    | fork j y z => exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj h).1))
  | fork i x z ih jh =>
    cases y with
    | atom j => exact False.elim (Nat.zero_ne_one (natCode_inj (join_inj h).1).symm)
    | fork j u v =>
      have e := join_inj (join_inj h).2
      have w := join_inj e.2
      rw [e.1,ih w.1,jh w.2]

theorem boundedColors {V : Color → Prop} (h : ∀ x, V x → Bound b x) :
    ∃ f : Subtype V → I b, Function.Injective f :=
  ⟨fun x => colorCode x.val, fun x y e =>
    Subtype.ext (colorCode_inj (h x.val x.property) (h y.val y.property) e)⟩

end ZFF.Ray
