import Init

/-!
# Semantics of the user's ZF_F

`Pure B n φ` is a derivation of first-order definability in a context
of n variables. Terms are parameters or projections. Each quantifier
takes one uniform subderivation in the extended context, so a family of
formulas depending on the value of a bound variable is not allowed.

The only nonlogical predicate available to these derivations is B.mem.
The constant S is permitted as a parameter, just like every other
element of the model. The external relation F occurs only in Models.
-/

namespace ZFF
universe u

structure Base (M : Type u) where
  mem : M → M → Prop

variable {M : Type u}

def Sub (B : Base M) (a b : M) : Prop :=
  ∀ x, B.mem x a → B.mem x b

def Pair (B : Base M) (a b p : M) : Prop :=
  ∀ x, B.mem x p ↔ x = a ∨ x = b

def Overlap (B : Base M) (a b : M) : Prop :=
  ∃ x, B.mem x a ∧ B.mem x b

/-- The variable with de Bruijn index zero is the first projection. -/
def Ctx (M : Type u) : Nat → Type u
  | 0 => PUnit
  | n + 1 => M × Ctx M n

inductive Term : (n : Nat) → (Ctx M n → M) → Prop where
  | param {n : Nat} (a : M) : Term n (fun _ => a)
  | here {n : Nat} : Term (n+1) (fun (ρ : Ctx M (n+1)) => ρ.1)
  | up {n : Nat} {t : Ctx M n → M} (ht : Term n t) :
      Term (n+1) (fun (ρ : Ctx M (n+1)) => t ρ.2)

namespace Term
variable {n : Nat}
theorem v0 : Term (n+1) (fun (ρ : Ctx M (n+1)) => ρ.1) :=
  Term.here (M := M) (n := n)

theorem v1 : Term (n+2) (fun (ρ : Ctx M (n+2)) => ρ.2.1) :=
  Term.up (Term.here (M := M) (n := n))

theorem v2 : Term (n+3) (fun (ρ : Ctx M (n+3)) => ρ.2.2.1) :=
  Term.up (Term.up (Term.here (M := M) (n := n)))

theorem v3 : Term (n+4) (fun (ρ : Ctx M (n+4)) => ρ.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))

theorem v4 : Term (n+5) (fun (ρ : Ctx M (n+5)) => ρ.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))

theorem v5 : Term (n+6) (fun (ρ : Ctx M (n+6)) => ρ.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))

theorem v6 : Term (n+7) (fun (ρ : Ctx M (n+7)) => ρ.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))

theorem v7 : Term (n+8) (fun (ρ : Ctx M (n+8)) => ρ.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))))

theorem v8 : Term (n+9) (fun (ρ : Ctx M (n+9)) => ρ.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))))

theorem v9 : Term (n+10) (fun (ρ : Ctx M (n+10)) => ρ.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))))))

theorem v10 : Term (n+11) (fun (ρ : Ctx M (n+11)) => ρ.2.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))))))

theorem v11 : Term (n+12) (fun (ρ : Ctx M (n+12)) => ρ.2.2.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n))))))))))))

theorem v12 : Term (n+13) (fun (ρ : Ctx M (n+13)) => ρ.2.2.2.2.2.2.2.2.2.2.2.2.1) :=
  Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.up (Term.here (M := M) (n := n)))))))))))))

end Term

inductive Pure (B : Base M) : (n : Nat) → (Ctx M n → Prop) → Prop where
  | mem {n} {s t : Ctx M n → M} (hs : Term n s) (ht : Term n t) :
      Pure B n (fun ρ => B.mem (s ρ) (t ρ))
  | eq {n} {s t : Ctx M n → M} (hs : Term n s) (ht : Term n t) :
      Pure B n (fun ρ => s ρ = t ρ)
  | and {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ ∧ q ρ)
  | or {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ ∨ q ρ)
  | imp {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ → q ρ)
  | iff {n} {p q : Ctx M n → Prop} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => p ρ ↔ q ρ)
  | neg {n} {p : Ctx M n → Prop} (hp : Pure B n p) :
      Pure B n (fun ρ => ¬ p ρ)
  | ex {n} {p : M → Ctx M n → Prop}
      (hp : Pure B (n+1) (fun ρ => p ρ.1 ρ.2)) :
      Pure B n (fun ρ => ∃ x, p x ρ)
  | all {n} {p : M → Ctx M n → Prop}
      (hp : Pure B (n+1) (fun ρ => p ρ.1 ρ.2)) :
      Pure B n (fun ρ => ∀ x, p x ρ)

namespace Pure
variable {B : Base M} {n : Nat} {a b p : Ctx M n → M}

theorem pair (ha : Term n a) (hb : Term n b) (hp : Term n p) :
    Pure B n (fun ρ => Pair B (a ρ) (b ρ) (p ρ)) := by
  refine Pure.all (p := fun z ρ => B.mem z (p ρ) ↔ z = a ρ ∨ z = b ρ) ?_
  exact Pure.iff (Pure.mem .here (Term.up hp))
    (Pure.or (Pure.eq .here (Term.up ha)) (Pure.eq .here (Term.up hb)))

theorem sub (ha : Term n a) (hb : Term n b) :
    Pure B n (fun ρ => Sub B (a ρ) (b ρ)) := by
  refine Pure.all (p := fun z ρ => B.mem z (a ρ) → B.mem z (b ρ)) ?_
  exact Pure.imp (Pure.mem .here (Term.up ha)) (Pure.mem .here (Term.up hb))

theorem overlap (ha : Term n a) (hb : Term n b) :
    Pure B n (fun ρ => Overlap B (a ρ) (b ρ)) := by
  refine Pure.ex (p := fun z ρ => B.mem z (a ρ) ∧ B.mem z (b ρ)) ?_
  exact Pure.and (Pure.mem .here (Term.up ha)) (Pure.mem .here (Term.up hb))

end Pure

/-- ZF in the pure membership language, with parameters. The empty-set
axiom also ensures that the carrier is inhabited. -/
structure ZF (B : Base M) : Prop where
  ext : ∀ x y, (∀ z, B.mem z x ↔ B.mem z y) → x = y
  empty : ∃ a, ∀ x, ¬ B.mem x a
  pair : ∀ a b, ∃ p, Pair B a b p
  union : ∀ a, ∃ b, ∀ y, B.mem y b ↔ ∃ x, B.mem x a ∧ B.mem y x
  power : ∀ x, ∃ p, ∀ y, B.mem y p ↔ Sub B y x
  infinity : ∃ i, (∃ e, B.mem e i ∧ ∀ x, ¬ B.mem x e) ∧
    ∀ x, B.mem x i → ∃ y, B.mem y i ∧ ∀ z, B.mem z y ↔ B.mem z x ∨ z = x
  foundation : ∀ a, (∃ y, B.mem y a) → ∃ x, B.mem x a ∧ ¬ Overlap B x a
  sep : ∀ (a : M) (φ : M → Prop), Pure B 1 (fun ρ => φ ρ.1) →
    ∃ b, ∀ x, B.mem x b ↔ B.mem x a ∧ φ x
  repl : ∀ (a : M) (φ : M → M → Prop), Pure B 2 (fun ρ => φ ρ.2.1 ρ.1) →
    (∀ x, B.mem x a → ∃ y, φ x y ∧ ∀ z, φ x z → z = y) →
    ∃ b, ∀ y, B.mem y b ↔ ∃ x, B.mem x a ∧ φ x y

namespace ZF
variable {B : Base M}

theorem compose (h : ZF B) (s A D' : M) :
    ∃ C, ∀ c, B.mem c C ↔ B.mem c s ∧ ∃ u v, B.mem u A ∧ B.mem v D' ∧
      ∃ x y z, Pair B x y u ∧ Pair B y z v ∧ Pair B x z c := by
  apply h.sep s (fun c => ∃ u v, B.mem u A ∧ B.mem v D' ∧
    ∃ x y z, Pair B x y u ∧ Pair B y z v ∧ Pair B x z c)
  exact .ex (.ex (.and (.mem .v1 (.param A)) (.and (.mem .v0 (.param D'))
    (.ex (.ex (.ex (.and (.pair .v2 .v1 .v4)
      (.and (.pair .v1 .v0 .v3) (.pair .v2 .v0 .v5)))))))))

theorem filterOverlap (h : ZF B) (s : M) :
    ∃ J, ∀ p, B.mem p J ↔ B.mem p s ∧ ∃ x y, Pair B x y p ∧ Overlap B x y := by
  apply h.sep s (fun p => ∃ x y, Pair B x y p ∧ Overlap B x y)
  exact .ex (.ex (.and (.pair .v1 .v0 .v2) (.overlap .v1 .v0)))

end ZF

/-- Seven extra axioms. Individual variables range over the whole
ambient carrier. In particular Surj ranges over *all* internal subsets. -/
structure Models (B : Base M) (S : M) (F : M → M → Prop) : Prop where
  zf : ZF B
  D : ∀ x, (∃ y, F x y) ↔ B.mem x S
  CD : ∀ x y, F x y → Sub B y S
  I : ∀ a b c d, F a b → F c d → (a = c ↔ b = d)
  Surj : ∀ y, Sub B y S → ∃ x, F x y
  U : ∀ a, Sub B a S → ∃ b, ∀ y, B.mem y b ↔ ∃ x z, B.mem x a ∧ F x z ∧ B.mem y z
  UC : ∀ A D', Sub B A S → Sub B D' S → ∃ C, ∀ c, B.mem c C ↔
    ∃ a b u v w, B.mem a A ∧ B.mem b D' ∧ F a u ∧ F b v ∧ F c w ∧
    ∃ x y z, Pair B x y u ∧ Pair B y z v ∧ Pair B x z w
  UIRS : ∃ J, ∀ x, B.mem x J ↔ ∃ y a b, F x y ∧ Pair B a b y ∧
    ∃ u v, F a u ∧ F b v ∧ ∃ c, B.mem c u ∧ B.mem c v

/-- Semantic model existence at the chosen universe. -/
def HasModel : Prop :=
  ∃ (M : Type u) (B : Base M) (S : M) (F : M → M → Prop), Models B S F

end ZFF
