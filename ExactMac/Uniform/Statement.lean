import ExactMac.Uniform.Tower
import ExactMac.GraphLimit

/-!
# Frames, closed systems and isomorphisms as sets of the model

Every object below is a set of the model of Mac. `Pow Y` is the power set in
the model and the ambient `Y` is a set of the model.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd]

/-- A frame: a set of points and a set of relations. -/
structure IFr (Y : Type) [Int Y] where
  pts : Pow Y
  rel : Pow (Pow (Y × Y))

/-- An isomorphism of frames, as a set I of ordered pairs. -/
def Iso {Y Z : Type} [Int Y] [Int Z] (A : IFr Y) (B : IFr Z) : Prop := ∃ I : Pow (Y × Z),
  (∀ x y, I (x, y) → A.pts x ∧ B.pts y) ∧
  (∀ x, A.pts x → ∃ y, I (x, y)) ∧ (∀ y, B.pts y → ∃ x, I (x, y)) ∧
  (∀ x y x' y', I (x, y) → I (x', y') → (x = x' ↔ y = y')) ∧
  (∀ r, A.rel r → ∃ s, B.rel s ∧ ∀ x y x' y', I (x, y) → I (x', y') → (r (x, x') ↔ s (y, y'))) ∧
  ∀ s, B.rel s → ∃ r, A.rel r ∧ ∀ x y x' y', I (x, y) → I (x', y') → (r (x, x') ↔ s (y, y'))

/-- b is the set {x, y}. -/
def Two {X : Type} [Int X] (b : Pow X) (x y : X) : Prop := ∀ t, b t ↔ t = x ∨ t = y

/-- A closed system: a set X of points, a set B of subsets of X, a set R of
relations on X and a set Q of relations on B, with the closure conditions. -/
structure ISys (X : Type) [Int X] where
  B : Pow (Pow X)
  R : Pow (Pow (X × X))
  Q : Pow (Pow (Pow X × Pow X))
  on : ∀ q, Q q → ∀ b c, q (b, c) → B b ∧ B c
  stroke : ∀ a, B a → ∀ b, B b → ∃ s, B s ∧ ∀ x, s x ↔ ¬ (a x ∧ b x)
  single : ∀ a, ∃ s, B s ∧ ∀ x, s x ↔ x = a
  loops : ∀ r, R r → ∃ s, B s ∧ ∀ x, s x ↔ r (x, x)
  diagonal : ∀ b, B b → ∃ r, R r ∧ ∀ x, r (x, x) ↔ b x
  union : ∀ q, Q q → ∃ s, B s ∧ ∀ x, s x ↔ ∃ c, q (c, c) ∧ c x
  comp : ∀ q, Q q → ∀ q', Q q' → ∃ s, Q s ∧ ∀ c, B c → (s (c, c) ↔
    ∃ x y z, ∃ d e : Pow X, Two d x y ∧ Two e y z ∧ Two c x z ∧ q (d, d) ∧ q' (e, e))
  overlap : ∃ q, Q q ∧ ∀ b c, B b → B c → (q (b, c) ↔ ∃ x, b x ∧ c x)
  hat : ∀ r, R r → ∃ q, Q q ∧ ∀ b, B b → (q (b, b) ↔ ∃ x y, Two b x y ∧ r (x, y))

def ISys.points {X : Type} [Int X] (s : ISys X) : IFr X := ⟨⟨fun _ => True, .const _⟩, s.R⟩
def ISys.sets {X : Type} [Int X] (s : ISys X) : IFr (Pow X) := ⟨s.B, s.Q⟩

/-- The frame with index p in a family given by two sets of the model. -/
def fam {I Y : Type} [Int I] [Int Y] (P : Pow (I × Y)) (R : Pow (I × Pow (Y × Y))) (p : I) : IFr Y :=
  ⟨⟨fun y => P (p, y), P.ok.slice p⟩, ⟨fun s => R (p, s), R.ok.slice p⟩⟩

/-- The statement of Lemma 7 in one model of Mac. For every number n of the
model and every tower t of height n+1 there is a family F(i,j,l) of frames
such that, for a < b < c < d ≤ n, some closed system has point frame
isomorphic to F(a,b,c) and set frame isomorphic to F(b,c,d). -/
def Lemma7 : Prop := ∀ (n : N) (F : M) (t : N → M), IsTower n F t →
  ∃ (Y : Type) (_ : Int Y) (P : Pow ((N × N × N) × Y)) (R : Pow ((N × N × N) × Pow (Y × Y))),
    ∀ a b c d, LT a b → LT b c → LT c d → LE d n →
      ∃ (X : Type) (_ : Int X) (s : ISys X),
        Iso s.points (fam P R (a, b, c)) ∧ Iso s.sets (fam P R (b, c, d))
end ExactMac.Internal.Uniform
