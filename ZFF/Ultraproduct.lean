import ZFF.Theory
import ZFF.Filter
import ZFF.Incidence

/-!
# Ultraproducts for the pure ZF reduct

The model carrier is a quotient of dependent sections. Formula transfer for
the two schemes is an induction on the derivation of `Pure` in the product.
The factor predicates produced in this induction have explicit derivations
of `Pure`. All quantifiers in the product range over the entire quotient.
-/
namespace ZFF
universe u

def sectionSetoid (D : FreeFilter) (M : Nat → Type u) : Setoid (∀ i, M i) where
  r s t := D.big (fun i => s i = t i)
  iseqv := {
    refl := fun _ => D.mono D.top (fun _ _ => rfl)
    symm := fun h => D.mono h (fun _ e => e.symm)
    trans := fun h k => D.mono (D.inter h k) (fun _ e => e.1.trans e.2) }

def UProd (D : FreeFilter) (M : Nat → Type u) := Quotient (sectionSetoid D M)

namespace UProd

variable (D : FreeFilter) {M : Nat → Type u}

def mk (s : ∀ i, M i) : UProd D M := Quotient.mk (sectionSetoid D M) s

theorem mk_eq (s t : ∀ i, M i) :
    mk D s = mk D t ↔ D.big (fun i => s i = t i) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem surj (x : UProd D M) : ∃ s, mk D s = x :=
  Quotient.exists_rep x

variable (B : ∀ i, Base (M i))

def base : Base (UProd D M) where
  mem := Quotient.lift₂ (fun s t => D.big (fun i => (B i).mem (s i) (t i)))
    (by
      intro s t s' t' hs ht
      change D.big (fun i => s i = s' i) at hs
      change D.big (fun i => t i = t' i) at ht
      apply propext
      constructor
      · intro h
        exact D.mono (D.inter h (D.inter hs ht)) (fun _ e =>
          e.2.1 ▸ e.2.2 ▸ e.1)
      · intro h
        exact D.mono (D.inter h (D.inter hs ht)) (fun _ e =>
          e.2.1.symm ▸ e.2.2.symm ▸ e.1))

theorem mem_mk (s t : ∀ i, M i) :
    (base D B).mem (mk D s) (mk D t) ↔ D.big (fun i => (B i).mem (s i) (t i)) :=
  Iff.rfl

/-- Truth in the product is equivalent to truth on a large set of indices. -/
def Transfer (p : Prop) (q : Nat → Prop) : Prop := p ↔ D.big q

namespace Transfer
variable {D : FreeFilter} {p p' : Prop} {q q' : Nat → Prop}

theorem neg (t : Transfer D p q) : Transfer D (¬p) (fun i => ¬q i) :=
  (not_congr t).trans (D.neg q).symm

theorem and (t : Transfer D p q) (t' : Transfer D p' q') :
    Transfer D (p ∧ p') (fun i => q i ∧ q' i) :=
  (and_congr t t').trans (D.and q q').symm

theorem or (t : Transfer D p q) (t' : Transfer D p' q') :
    Transfer D (p ∨ p') (fun i => q i ∨ q' i) :=
  (or_congr t t').trans (D.or q q').symm

theorem imp (t : Transfer D p q) (t' : Transfer D p' q') :
    Transfer D (p → p') (fun i => q i → q' i) := by
  unfold Transfer at *
  rw [D.imp q q', t, t']

theorem iff (t : Transfer D p q) (t' : Transfer D p' q') :
    Transfer D (p ↔ p') (fun i => q i ↔ q' i) :=
  (iff_congr t t').trans (D.iff q q').symm

theorem ex (a : ∀ i, M i) {P : UProd D M → Prop} {Q : ∀ i, M i → Prop}
    (h : ∀ s : ∀ i, M i, Transfer D (P (mk D s)) (fun i => Q i (s i))) :
    Transfer D (∃ x, P x) (fun i => ∃ x, Q i x) := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s, rfl⟩ := surj D x
    exact D.mono ((h s).mp hx) (fun i e => ⟨s i, e⟩)
  · intro hx
    let s : ∀ i, M i := fun i => if e : ∃ x, Q i x then Classical.choose e else a i
    refine ⟨mk D s, (h s).mpr (D.mono hx ?_)⟩
    intro i e
    simpa only [s, dite_eq_left e] using Classical.choose_spec e

theorem all (a : ∀ i, M i) {P : UProd D M → Prop} {Q : ∀ i, M i → Prop}
    (h : ∀ s : ∀ i, M i, Transfer D (P (mk D s)) (fun i => Q i (s i))) :
    Transfer D (∀ x, P x) (fun i => ∀ x, Q i x) := by
  have t := neg (ex a (P := fun x => ¬P x) (Q := fun i x => ¬Q i x)
    (fun s => neg (h s)))
  simpa only [Transfer, not_exists, Classical.not_not] using t

theorem of_each (h : ∀ i, q i) (t : Transfer D p q) : p :=
  t.mpr (D.mono D.top (fun i _ => h i))

end Transfer

theorem pair_mk (x y p : ∀ i, M i) :
    Pair (base D B) (mk D x) (mk D y) (mk D p) ↔
      D.big (fun i => Pair (B i) (x i) (y i) (p i)) := by
  change Transfer D (∀ z, _ ↔ z = _ ∨ z = _) (fun i => ∀ z, _ ↔ z = _ ∨ z = _)
  apply Transfer.all x
  intro z
  exact Transfer.iff (mem_mk D B z p) (Transfer.or (mk_eq D z x) (mk_eq D z y))

theorem sub_mk (x y : ∀ i, M i) :
    Sub (base D B) (mk D x) (mk D y) ↔ D.big (fun i => Sub (B i) (x i) (y i)) := by
  unfold Sub
  apply Transfer.all x
  intro z
  exact Transfer.imp (mem_mk D B z x) (mem_mk D B z y)

theorem edge_mk (R x y : ∀ i, M i) :
    Edge (base D B) (mk D R) (mk D x) (mk D y) ↔
      D.big (fun i => Edge (B i) (R i) (x i) (y i)) := by
  unfold Edge
  apply Transfer.ex x
  intro p
  exact Transfer.and (mem_mk D B p R) (pair_mk D B x y p)


def env : ∀ n, (∀ i, Ctx (M i) n) → Ctx (UProd D M) n
  | 0, _ => PUnit.unit
  | n+1, ρ => (mk D (fun i => (ρ i).1), env n (fun i => (ρ i).2))

theorem sectionTerm {n : Nat} {s : Ctx (UProd D M) n → UProd D M} (hs : Term n s) :
    ∃ f : ∀ i, Ctx (M i) n → M i, (∀ i, Term n (f i)) ∧
      ∀ ρ : ∀ i, Ctx (M i) n, s (env D n ρ) = mk D (fun i => f i (ρ i)) := by
  induction hs with
  | param a =>
    obtain ⟨t,rfl⟩ := surj D a
    exact ⟨fun i _ => t i, fun i => .param (t i), fun _ => rfl⟩
  | here =>
    exact ⟨fun _ ρ => ρ.1, fun _ => .here, fun _ => rfl⟩
  | up ht ih =>
    obtain ⟨f,hf,eq⟩ := ih
    exact ⟨fun i ρ => f i ρ.2, fun i => .up (hf i), fun ρ => eq (fun i => (ρ i).2)⟩

/-- Every purely definable product predicate admits a uniform factor
presentation. In particular the factor presentations are themselves pure. -/
theorem sectionPure (a : ∀ i, M i) {n : Nat} {p : Ctx (UProd D M) n → Prop}
    (hp : Pure (base D B) n p) :
    ∃ f : ∀ i, Ctx (M i) n → Prop, (∀ i, Pure (B i) n (f i)) ∧
      ∀ ρ : ∀ i, Ctx (M i) n, Transfer D (p (env D n ρ)) (fun i => f i (ρ i)) := by
  induction hp with
  | mem hs ht =>
    obtain ⟨s,hs',se⟩ := sectionTerm D hs
    obtain ⟨t,ht',te⟩ := sectionTerm D ht
    refine ⟨fun i ρ => (B i).mem (s i ρ) (t i ρ), fun i => .mem (hs' i) (ht' i), ?_⟩
    intro ρ
    dsimp only
    rw [se ρ, te ρ]
    exact mem_mk D B _ _
  | eq hs ht =>
    obtain ⟨s,hs',se⟩ := sectionTerm D hs
    obtain ⟨t,ht',te⟩ := sectionTerm D ht
    refine ⟨fun i ρ => s i ρ = t i ρ, fun i => .eq (hs' i) (ht' i), ?_⟩
    intro ρ
    dsimp only
    rw [se ρ, te ρ]
    exact mk_eq D _ _
  | and _ _ ih ik =>
    obtain ⟨f,hf,fe⟩ := ih
    obtain ⟨g,hg,ge⟩ := ik
    exact ⟨fun i ρ => f i ρ ∧ g i ρ, fun i => .and (hf i) (hg i),
      fun ρ => Transfer.and (fe ρ) (ge ρ)⟩
  | or _ _ ih ik =>
    obtain ⟨f,hf,fe⟩ := ih
    obtain ⟨g,hg,ge⟩ := ik
    exact ⟨fun i ρ => f i ρ ∨ g i ρ, fun i => .or (hf i) (hg i),
      fun ρ => Transfer.or (fe ρ) (ge ρ)⟩
  | imp _ _ ih ik =>
    obtain ⟨f,hf,fe⟩ := ih
    obtain ⟨g,hg,ge⟩ := ik
    exact ⟨fun i ρ => f i ρ → g i ρ, fun i => .imp (hf i) (hg i),
      fun ρ => Transfer.imp (fe ρ) (ge ρ)⟩
  | iff _ _ ih ik =>
    obtain ⟨f,hf,fe⟩ := ih
    obtain ⟨g,hg,ge⟩ := ik
    exact ⟨fun i ρ => f i ρ ↔ g i ρ, fun i => .iff (hf i) (hg i),
      fun ρ => Transfer.iff (fe ρ) (ge ρ)⟩
  | neg _ ih =>
    obtain ⟨f,hf,fe⟩ := ih
    exact ⟨fun i ρ => ¬f i ρ, fun i => .neg (hf i), fun ρ => Transfer.neg (fe ρ)⟩
  | ex _ ih =>
    obtain ⟨f,hf,fe⟩ := ih
    refine ⟨fun i ρ => ∃ x, f i (x,ρ),
      fun i => .ex (p := fun x ρ => f i (x,ρ)) (hf i), ?_⟩
    intro ρ
    apply Transfer.ex a
    intro x
    exact fe (fun i => (x i,ρ i))
  | all _ ih =>
    obtain ⟨f,hf,fe⟩ := ih
    refine ⟨fun i ρ => ∀ x, f i (x,ρ),
      fun i => .all (p := fun x ρ => f i (x,ρ)) (hf i), ?_⟩
    intro ρ
    apply Transfer.all a
    intro x
    exact fe (fun i => (x i,ρ i))


/-- The ultraproduct satisfies all the listed ZF axioms and both full
parameterized schemes, for every derivation of pure definability. -/
theorem zf (z : ∀ i, ZF (B i)) : ZF (base D B) := by
  let d : ∀ i, M i := fun i => Classical.choose (z i).empty
  have m := mem_mk D B
  have e := mk_eq D (M := M)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · refine Transfer.of_each (D := D) (fun i => (z i).ext) ?_
    apply Transfer.all d
    intro x
    apply Transfer.all d
    intro y
    refine Transfer.imp ?_ (e x y)
    apply Transfer.all d
    intro w
    exact Transfer.iff (m w x) (m w y)
  · refine Transfer.of_each (D := D) (fun i => (z i).empty) ?_
    apply Transfer.ex d
    intro a
    apply Transfer.all d
    intro x
    exact Transfer.neg (m x a)
  · refine Transfer.of_each (D := D) (fun i => (z i).pair) ?_
    apply Transfer.all d
    intro a
    apply Transfer.all d
    intro b
    apply Transfer.ex d
    intro p
    exact pair_mk D B a b p
  · refine Transfer.of_each (D := D) (fun i => (z i).union) ?_
    apply Transfer.all d
    intro a
    apply Transfer.ex d
    intro b
    apply Transfer.all d
    intro y
    refine Transfer.iff (m y b) ?_
    apply Transfer.ex d
    intro x
    exact Transfer.and (m x a) (m y x)
  · refine Transfer.of_each (D := D) (fun i => (z i).power) ?_
    apply Transfer.all d
    intro x
    apply Transfer.ex d
    intro p
    apply Transfer.all d
    intro y
    exact Transfer.iff (m y p) (sub_mk D B y x)
  · refine Transfer.of_each (D := D) (fun i => (z i).infinity) ?_
    apply Transfer.ex d
    intro I
    apply Transfer.and
    · apply Transfer.ex d
      intro a
      refine Transfer.and (m a I) ?_
      apply Transfer.all d
      intro x
      exact Transfer.neg (m x a)
    · apply Transfer.all d
      intro x
      refine Transfer.imp (m x I) ?_
      apply Transfer.ex d
      intro y
      refine Transfer.and (m y I) ?_
      apply Transfer.all d
      intro w
      exact Transfer.iff (m w y) (Transfer.or (m w x) (e w x))
  · refine Transfer.of_each (D := D) (fun i => (z i).foundation) ?_
    apply Transfer.all d
    intro a
    apply Transfer.imp
    · apply Transfer.ex d
      intro x
      exact m x a
    · apply Transfer.ex d
      intro x
      refine Transfer.and (m x a) (Transfer.neg ?_)
      unfold Overlap
      apply Transfer.ex d
      intro w
      exact Transfer.and (m w x) (m w a)
  · intro a φ hφ
    obtain ⟨s,rfl⟩ := surj D a
    obtain ⟨f,hf,t⟩ := sectionPure D B d hφ
    refine Transfer.of_each (D := D) (fun i =>
      (z i).sep (s i) (fun x => f i (x,PUnit.unit)) (hf i)) ?_
    apply Transfer.ex d
    intro b
    apply Transfer.all d
    intro x
    exact Transfer.iff (m x b) (Transfer.and (m x s) (t (fun i => (x i,PUnit.unit))))
  · intro a φ hφ
    obtain ⟨s,rfl⟩ := surj D a
    obtain ⟨f,hf,t⟩ := sectionPure D B d hφ
    have r (x y : ∀ i, M i) :
        Transfer D (φ (mk D x) (mk D y)) (fun i => f i (y i,x i,PUnit.unit)) :=
      t (fun i => (y i,x i,PUnit.unit))
    refine Transfer.of_each (D := D) (fun i =>
      (z i).repl (s i) (fun x y => f i (y,x,PUnit.unit)) (hf i)) ?_
    apply Transfer.imp
    · apply Transfer.all d
      intro x
      refine Transfer.imp (m x s) ?_
      apply Transfer.ex d
      intro y
      refine Transfer.and (r x y) ?_
      apply Transfer.all d
      intro w
      exact Transfer.imp (r x w) (e w y)
    · apply Transfer.ex d
      intro b
      apply Transfer.all d
      intro y
      refine Transfer.iff (m y b) ?_
      apply Transfer.ex d
      intro x
      exact Transfer.and (m x s) (r x y)

end UProd
end ZFF
