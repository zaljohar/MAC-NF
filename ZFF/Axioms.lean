import ZFF.Language

/-!
# Axioms as formulas

All expressions below are finite syntax, interpreted by `Formula.trueAt`.
The indices in a quantifier body start at zero for the newest variable.
In the two schemes, any variables after the distinguished ones are
free parameters. The `pure` restriction applies to the formula supplied
to the scheme, before capture-avoiding substitution.
-/

namespace ZFF.FOL
open T Formula
universe u

namespace Sentence

def subset (a b : T) : Formula :=
  all (imp (mem (v 0) (a.sub shift)) (mem (v 0) (b.sub shift)))

def pair (a b p : T) : Formula :=
  all (bi (mem (v 0) (p.sub shift))
    (disj (eq (v 0) (a.sub shift)) (eq (v 0) (b.sub shift))))

def overlap (a b : T) : Formula :=
  ex (conj (mem (v 0) (a.sub shift)) (mem (v 0) (b.sub shift)))

def extensionality : Formula :=
  all (all (imp (all (bi (mem (v 0) (v 2)) (mem (v 0) (v 1)))) (eq (v 1) (v 0))))

def empty : Formula :=
  ex (all (imp (mem (v 0) (v 1)) bot))

def pairing : Formula :=
  all (all (ex (pair (v 2) (v 1) (v 0))))

def union : Formula :=
  all (ex (all (bi (mem (v 0) (v 1))
    (ex (conj (mem (v 0) (v 3)) (mem (v 1) (v 0)))))))

def power : Formula :=
  all (ex (all (bi (mem (v 0) (v 1)) (subset (v 0) (v 2)))))

def infinity : Formula :=
  ex (conj (ex (conj (mem (v 0) (v 1)) (all (imp (mem (v 0) (v 1)) bot))))
    (all (imp (mem (v 0) (v 1))
      (ex (conj (mem (v 0) (v 2))
        (all (bi (mem (v 0) (v 1)) (disj (mem (v 0) (v 2)) (eq (v 0) (v 2))))))))))

def foundation : Formula :=
  all (imp (ex (mem (v 0) (v 1)))
    (ex (conj (mem (v 0) (v 1)) (imp (overlap (v 0) (v 1)) bot))))

/-- φ has argument x at index zero, then the free parameters. -/
def sep (φ : Formula) : Formula :=
  all (ex (all (bi (mem (v 0) (v 1))
    (conj (mem (v 0) (v 2)) (φ.sub (push (v 0) (fun i => v (i+3))))))))

/-- Install y and x as the first two variables of φ. -/
def rel (φ : Formula) (y x k : Nat) : Formula :=
  φ.sub (push (v y) (push (v x) (fun i => v (i+k))))

/-- φ has output y at 0, input x at 1, then the free parameters. -/
def repl (φ : Formula) : Formula :=
  all (imp
    (all (imp (mem (v 0) (v 1))
      (ex (conj (rel φ 0 1 3)
        (all (imp (rel φ 0 2 4) (eq (v 0) (v 1))))))))
    (ex (all (bi (mem (v 0) (v 1))
      (ex (conj (mem (v 0) (v 3)) (rel φ 1 0 4)))))))

def domain : Formula :=
  all (bi (ex (graph (v 1) (v 0))) (mem (v 0) s))

def codomain : Formula :=
  all (all (imp (graph (v 1) (v 0)) (subset (v 0) s)))

def injectivity : Formula :=
  all (all (all (all (imp (graph (v 3) (v 2)) (imp (graph (v 1) (v 0))
    (bi (eq (v 3) (v 1)) (eq (v 2) (v 0))))))))

def surjectivity : Formula :=
  all (imp (subset (v 0) s) (ex (graph (v 0) (v 1))))

def imageUnion : Formula :=
  all (imp (subset (v 0) s)
    (ex (all (bi (mem (v 0) (v 1))
      (ex (ex (conj (mem (v 1) (v 4))
        (conj (graph (v 1) (v 0)) (mem (v 2) (v 0))))))))))

def compositionBody : Formula :=
  conj (mem (v 4) (v 8))
    (conj (mem (v 3) (v 7))
      (conj (graph (v 4) (v 2))
        (conj (graph (v 3) (v 1))
          (conj (graph (v 5) (v 0))
            (ex (ex (ex (conj (pair (v 2) (v 1) (v 5))
              (conj (pair (v 1) (v 0) (v 4)) (pair (v 2) (v 0) (v 3)))))))))))

def composition : Formula :=
  all (all (imp (subset (v 1) s) (imp (subset (v 0) s)
    (ex (all (bi (mem (v 0) (v 1)) (ex (ex (ex (ex (ex compositionBody)))))))))))

def intersectionBody : Formula :=
  conj (graph (v 3) (v 2))
    (conj (pair (v 1) (v 0) (v 2))
      (ex (ex (conj (graph (v 3) (v 1))
        (conj (graph (v 2) (v 0)) (overlap (v 1) (v 0)))))))

def intersection : Formula :=
  ex (all (bi (mem (v 0) (v 1)) (ex (ex (ex intersectionBody)))))

end Sentence

inductive Axiom : Formula → Prop where
  | extensionality : Axiom Sentence.extensionality
  | empty : Axiom Sentence.empty
  | pairing : Axiom Sentence.pairing
  | union : Axiom Sentence.union
  | power : Axiom Sentence.power
  | infinity : Axiom Sentence.infinity
  | foundation : Axiom Sentence.foundation
  | sep (φ : Formula) (hp : φ.pure) : Axiom (Sentence.sep φ)
  | repl (φ : Formula) (hp : φ.pure) : Axiom (Sentence.repl φ)
  | D : Axiom Sentence.domain
  | CD : Axiom Sentence.codomain
  | I : Axiom Sentence.injectivity
  | Surj : Axiom Sentence.surjectivity
  | U : Axiom Sentence.imageUnion
  | UC : Axiom Sentence.composition
  | UIRS : Axiom Sentence.intersection

variable {M : Type u} (w : World M)

theorem sep_true (h : ZF w.B) (ρ : Nat → M) (φ : Formula) (hp : φ.pure) :
    (Sentence.sep φ).trueAt w ρ := by
  have hv : Allowed (n := 0) (fun _ => ρ) := fun i => Term.param (ρ i)
  intro a
  obtain ⟨b, hb⟩ := h.sep a (fun x => φ.trueAt w (push x ρ))
    (φ.definable w hp hv.under)
  refine ⟨b, ?_⟩
  intro x
  change w.B.mem x b ↔ w.B.mem x a ∧
    (φ.sub (push (v 0) (fun i => v (i+3)))).trueAt w (push x (push b (push a ρ)))
  have e : reval w (push x (push b (push a ρ)))
      (push (v 0) (fun i => v (i+3))) = push x ρ := by
    funext i; cases i <;> rfl
  rw [Formula.sub_true, e]
  exact hb x

theorem rel_true (φ : Formula) (ρ : Nat → M) (y x k : Nat) :
    (Sentence.rel φ y x k).trueAt w ρ ↔
      φ.trueAt w (push (ρ y) (push (ρ x) (fun i => ρ (i+k)))) := by
  have e : reval w ρ (push (v y) (push (v x) (fun i => v (i+k)))) =
      push (ρ y) (push (ρ x) (fun i => ρ (i+k))) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => cases i <;> rfl
  unfold Sentence.rel
  rw [Formula.sub_true, e]

theorem repl_true (h : ZF w.B) (ρ : Nat → M) (φ : Formula) (hp : φ.pure) :
    (Sentence.repl φ).trueAt w ρ := by
  have hv : Allowed (n := 0) (fun _ => ρ) := fun i => Term.param (ρ i)
  simp only [Sentence.repl, Formula.trueAt, rel_true]
  intro a
  exact h.repl a (fun x y => φ.trueAt w (push y (push x ρ)))
    (φ.definable w hp hv.under.under)

set_option maxHeartbeats 800000 in
theorem Axiom.sound (h : Models w.B w.S w.F) (ρ : Nat → M)
    {p : Formula} (ax : Axiom p) : p.trueAt w ρ := by
  cases ax with
  | extensionality => exact h.zf.ext
  | empty => exact h.zf.empty
  | pairing => exact h.zf.pair
  | union => exact h.zf.union
  | power => exact h.zf.power
  | infinity => exact h.zf.infinity
  | foundation => exact h.zf.foundation
  | sep φ hp => exact sep_true w h.zf ρ φ hp
  | repl φ hp => exact repl_true w h.zf ρ φ hp
  | D => exact h.D
  | CD => exact h.CD
  | I => exact h.I
  | Surj => exact h.Surj
  | U => exact h.U
  | UC => exact h.UC
  | UIRS => exact h.UIRS

end ZFF.FOL
