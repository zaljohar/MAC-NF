import StrictHomogeneity.BoundedBoffa
import DirectStratification

/-!
# Boffa's Z₀ with S and F

The ambient membership relation is E. S is the nonempty set of *all*
Quine atoms. The last seven fields follow the relational presentation in
zaljohar/ZF_F, ZFF/Theory.lean. Separation is in the pure membership
language with ordinary set parameters. No formula of its schema contains F.
-/

namespace BoffaF

open StrictHomogeneity
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa

def Sub {M : Type} (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x a → E x b

def Pair {M : Type} (E : M → M → Prop) (a b p : M) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

structure Model (M : Type) (E : M → M → Prop) (S : M) (F : M → M → Prop) : Prop where
  ext : Extensional E
  pair : HasPairs E
  union : HasUnions E
  power : HasPowerSets E
  sep : BoundedSeparation E
  inhabited : ∃ x, E x S
  atoms : ∀ x, E x S ↔ ∀ y, E y x ↔ y = x
  D : ∀ x, (∃ y, F x y) ↔ E x S
  CD : ∀ x y, F x y → Sub E y S
  I : ∀ a b c d, F a b → F c d → (a = c ↔ b = d)
  Surj : ∀ y, Sub E y S → ∃ x, F x y
  U : ∀ a, Sub E a S → ∃ b, ∀ y, E y b ↔ ∃ x z, E x a ∧ F x z ∧ E y z
  UC : ∀ A D', Sub E A S → Sub E D' S → ∃ C, ∀ c, E c C ↔
    ∃ a b u v w, E a A ∧ E b D' ∧ F a u ∧ F b v ∧ F c w ∧
      ∃ x y z, Pair E x y u ∧ Pair E y z v ∧ Pair E x z w
  UIRS : ∃ J, ∀ x, E x J ↔ ∃ y a b, F x y ∧ Pair E a b y ∧
    ∃ u v, F a u ∧ F b v ∧ ∃ c, E c u ∧ E c v

/-- Model existence in the membership language expanded by S and F. -/
def HasBoffaF : Prop :=
  ∃ (M : Type) (E : M → M → Prop) (S : M) (F : M → M → Prop), Model M E S F

/-- NF presented by Extensionality and Al-Johar's five existence axioms.
The operations in Basis choose witnesses. The full comprehension consequence
is available through DirectStratification. -/
def HasNF : Prop :=
  ∃ (A : Type) (N : FiveAxiomBasis.Basis A),
    ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y

end BoffaF
