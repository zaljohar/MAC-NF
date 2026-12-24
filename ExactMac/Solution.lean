import BoffaF.Definitions

/-!
# A bijection between points and subsets with the seven clauses

This is what the seven F-axioms say about F, with S replaced by a set X of
points and the subsets of S by a family B of subsets of X. The clauses D, CD, I
and Surj say that f is a bijection from X onto B. The clauses U, UC and UIRS are
the last three fields. The fields stroke and single hold in Mac_F by bounded
Separation and Pairing. No membership relation on X is mentioned here.
-/

namespace ExactMac

/-- b = {x,y}. -/
def IsPair {X : Type} (b : X → Prop) (x y : X) : Prop := ∀ t, b t ↔ t = x ∨ t = y

structure Solution (X : Type) where
  B : (X → Prop) → Prop
  f : X → (X → Prop)
  into : ∀ x, B (f x)
  inj : ∀ x y, f x = f y → x = y
  onto : ∀ b, B b → ∃ x, f x = b
  stroke : ∀ a, B a → ∀ b, B b → B fun x => ¬ (a x ∧ b x)
  single : ∀ a, B fun x => x = a
  /-- clause U -/
  union : ∀ a, B a → B fun z => ∃ x, a x ∧ f x z
  /-- clause UC -/
  comp : ∀ a, B a → ∀ b, B b → B fun c => ∃ r s x y z, a r ∧ b s ∧
    IsPair (f r) x y ∧ IsPair (f s) y z ∧ IsPair (f c) x z
  /-- clause UIRS -/
  overlap : B fun c => ∃ x y, IsPair (f c) x y ∧ ∃ z, f x z ∧ f y z

/-- Define membership on X by: x is a member of y when x is in f(y). Then the
six axioms hold: Extensionality and the five axioms of the finite basis. -/
theorem Solution.six {X : Type} (S : Solution X) :
    ∃ N : FiveAxiomBasis.Basis X, (∀ x y, N.mem x y ↔ S.f y x) ∧
      ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y := by
  have name : ∀ b, S.B b → ∃ y, ∀ x, S.f y x ↔ b x := fun b hb =>
    (S.onto b hb).imp fun y h x => iff_of_eq (congrFun h x)
  choose st hst using fun a b => name _ (S.stroke _ (S.into a) _ (S.into b))
  choose si hsi using fun a => name _ (S.single a)
  choose un hun using fun a => name _ (S.union _ (S.into a))
  choose co hco using fun a b => name _ (S.comp _ (S.into a) _ (S.into b))
  obtain ⟨j, hj⟩ := name _ S.overlap
  refine ⟨⟨fun x y => S.f y x, st, hst, si, hsi, un, hun, co, fun a b y => (hco a b y).trans ?_,
    j, fun y => (hj y).trans ?_⟩, fun _ _ => Iff.rfl,
    fun x y h => S.inj x y (funext fun z => propext (h z))⟩
  · exact ⟨fun ⟨r, s, x, y, z, h1, h2, h3, h4, h5⟩ => ⟨x, y, z, r, s, h5, h1, h2, h3, h4⟩,
      fun ⟨x, y, z, r, s, h5, h1, h2, h3, h4⟩ => ⟨r, s, x, y, z, h1, h2, h3, h4, h5⟩⟩
  · exact ⟨fun ⟨x, y, h, z, h1, h2⟩ => ⟨x, y, z, h, h1, h2⟩,
      fun ⟨x, y, z, h, h1, h2⟩ => ⟨x, y, h, z, h1, h2⟩⟩

end ExactMac
