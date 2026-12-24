import Std
namespace ZFF.Force
class Site (P : Type) extends LE P where
  refl (p : P) : p ≤ p
  trans {p q r : P} : p ≤ q → q ≤ r → p ≤ r
  top : P
  le_top (p : P) : p ≤ top

structure Perm (X : Type) where
  f : X → X
  g : X → X
  left : ∀ x, g (f x) = x
  right : ∀ x, f (g x) = x

structure Iso (P : Type) [Site P] where
  f : P → P
  g : P → P
  left : ∀ p, g (f p) = p
  right : ∀ p, f (g p) = p
  ord : ∀ p q, f p ≤ f q ↔ p ≤ q
  top : f Site.top = Site.top

variable {P : Type} [Site P]
def Iso.inv (s : Iso P) : Iso P where
  f := s.g
  g := s.f
  left := s.right
  right := s.left
  ord p q := by simpa only [s.right] using (s.ord (s.g p) (s.g q)).symm
  top := by simpa only [s.top] using s.left Site.top

def Iso.mul (s t : Iso P) : Iso P where
  f x := s.f (t.f x)
  g x := t.g (s.g x)
  left x := by rw [s.left,t.left]
  right x := by rw [t.right,s.right]
  ord x y := (s.ord _ _).trans (t.ord _ _)
  top := by rw [t.top,s.top]

def Iso.id (P : Type) [Site P] : Iso P where
  f x := x
  g x := x
  left _ := rfl
  right _ := rfl
  ord _ _ := .rfl
  top := rfl

def Dense (p : P) (f : P → Prop) : Prop := ∀ q, q ≤ p → ∃ r, r ≤ q ∧ f r

structure Truth (P : Type) [Site P] where
  holds : P → Prop
  mono : ∀ {p q}, q ≤ p → holds p → holds q
  reg : ∀ {p}, Dense p holds → holds p

instance : CoeFun (Truth P) (fun _ => P → Prop) := ⟨Truth.holds⟩

namespace Truth
universe u
variable {A : Type u} {p q : P}

def cut (f : P → Prop) : Truth P where
  holds p := Dense p f
  mono h d r k := d r (Site.trans k h)
  reg d q h := by
    obtain ⟨r,h1,h2⟩ := d q h
    obtain ⟨s,h3,h4⟩ := h2 r (Site.refl r)
    exact ⟨s,Site.trans h3 h1,h4⟩

def const (P : Type) [Site P] (b : Prop) : Truth P where
  holds _ := b
  mono _ h := h
  reg := by intro p d; exact (d p (Site.refl p)).choose_spec.2

def and (s t : Truth P) : Truth P where
  holds p := s p ∧ t p
  mono h e := ⟨s.mono h e.1,t.mono h e.2⟩
  reg d :=
    ⟨s.reg (fun q h => (d q h).imp (fun _ k => ⟨k.1,k.2.1⟩)),
     t.reg (fun q h => (d q h).imp (fun _ k => ⟨k.1,k.2.2⟩))⟩

def imp (s t : Truth P) : Truth P where
  holds p := ∀ q, q ≤ p → s q → t q
  mono h e q k := e q (Site.trans k h)
  reg d q h z := by
    apply t.reg
    intro v k
    obtain ⟨r,hr,e⟩ := d v (Site.trans k h)
    exact ⟨r,hr,e r (Site.refl r) (s.mono (Site.trans hr k) z)⟩

def neg (s : Truth P) := s.imp (const P False)
def iff (s t : Truth P) := and (s.imp t) (t.imp s)
def or (s t : Truth P) := cut (fun p => s p ∨ t p)

def all (s : A → Truth P) : Truth P where
  holds p := ∀ a, s a p
  mono h e a := (s a).mono h (e a)
  reg d a := (s a).reg (fun q h => (d q h).imp (fun _ k => ⟨k.1,k.2 a⟩))

def ex (s : A → Truth P) : Truth P := cut (fun p => ∃ a, s a p)

theorem decide (t : Truth P) (p : P) : ∃ q, q ≤ p ∧ (t q ∨ t.neg q) := by
  by_cases h : ∃ q, q ≤ p ∧ t q
  · obtain ⟨q,hq,e⟩ := h
    exact ⟨q,hq,.inl e⟩
  · exact ⟨p,Site.refl p,.inr (fun q e t => h ⟨q,e,t⟩)⟩

theorem intro_ex {s : A → Truth P} (a : A) (h : s a p) : ex s p :=
  fun q k => ⟨q,Site.refl q,a,(s a).mono k h⟩
end Truth
end ZFF.Force
