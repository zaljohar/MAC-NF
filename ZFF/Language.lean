import ZFF.Theory

/-!
# First-order syntax and its interpretation

Variables are natural-number de Bruijn indices. Free indices are allowed
and serve as the ordinary parameters of axiom schemata. `shift` raises a
free index when a binder is crossed. `sub` is simultaneous substitution.
-/

namespace ZFF.FOL
universe u

inductive T where
  | v (i : Nat)
  | s

inductive Formula where
  | bot
  | eq (x y : T)
  | mem (x y : T)
  | graph (x y : T)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | imp (p q : Formula)
  | bi (p q : Formula)
  | all (p : Formula)
  | ex (p : Formula)

/-- A syntactic test. In particular, mentioning S is permitted. -/
def Formula.pure : Formula → Prop
  | .graph _ _ => False
  | .bot | .eq _ _ | .mem _ _ => True
  | .conj p q | .disj p q | .imp p q | .bi p q => p.pure ∧ q.pure
  | .all p | .ex p => p.pure

def push {α : Type u} (x : α) (ρ : Nat → α) : Nat → α
  | 0 => x
  | i + 1 => ρ i

def shift (i : Nat) : T := .v (i+1)

def T.sub (σ : Nat → T) : T → T
  | .v i => σ i
  | .s => .s

def lift (σ : Nat → T) : Nat → T :=
  push (.v 0) (fun i => (σ i).sub shift)

def Formula.sub (σ : Nat → T) : Formula → Formula
  | .bot => .bot
  | .eq x y => .eq (x.sub σ) (y.sub σ)
  | .mem x y => .mem (x.sub σ) (y.sub σ)
  | .graph x y => .graph (x.sub σ) (y.sub σ)
  | .conj p q => .conj (p.sub σ) (q.sub σ)
  | .disj p q => .disj (p.sub σ) (q.sub σ)
  | .imp p q => .imp (p.sub σ) (q.sub σ)
  | .bi p q => .bi (p.sub σ) (q.sub σ)
  | .all p => .all (p.sub (lift σ))
  | .ex p => .ex (p.sub (lift σ))

def Formula.weaken (p : Formula) := p.sub shift
def Formula.inst (p : Formula) (t : T) := p.sub (push t T.v)

variable {M : Type u}

structure World (M : Type u) where
  B : Base M
  S : M
  F : M → M → Prop

def T.val (w : World M) (ρ : Nat → M) : T → M
  | .v i => ρ i
  | .s => w.S

def Formula.trueAt (w : World M) (ρ : Nat → M) : Formula → Prop
  | .bot => False
  | .eq x y => x.val w ρ = y.val w ρ
  | .mem x y => w.B.mem (x.val w ρ) (y.val w ρ)
  | .graph x y => w.F (x.val w ρ) (y.val w ρ)
  | .conj p q => p.trueAt w ρ ∧ q.trueAt w ρ
  | .disj p q => p.trueAt w ρ ∨ q.trueAt w ρ
  | .imp p q => p.trueAt w ρ → q.trueAt w ρ
  | .bi p q => p.trueAt w ρ ↔ q.trueAt w ρ
  | .all p => ∀ x, p.trueAt w (push x ρ)
  | .ex p => ∃ x, p.trueAt w (push x ρ)

variable (w : World M)

def reval (ρ : Nat → M) (σ : Nat → T) (i : Nat) := (σ i).val w ρ

theorem T.sub_val (ρ : Nat → M) (σ : Nat → T) (t : T) :
    (t.sub σ).val w ρ = t.val w (reval w ρ σ) := by cases t <;> rfl

theorem reval_lift (ρ : Nat → M) (σ : Nat → T) (x : M) :
    reval w (push x ρ) (lift σ) = push x (reval w ρ σ) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    change ((σ i).sub shift).val w (push x ρ) = (σ i).val w ρ
    cases σ i <;> rfl

theorem Formula.sub_true (p : Formula) (ρ : Nat → M) (σ : Nat → T) :
    (p.sub σ).trueAt w ρ ↔ p.trueAt w (reval w ρ σ) := by
  induction p generalizing ρ σ with
  | bot => rfl
  | eq | mem | graph => simp only [sub, trueAt, T.sub_val]
  | conj p q hp hq | disj p q hp hq | imp p q hp hq | bi p q hp hq =>
    simp only [sub, trueAt, hp, hq]
  | all p hp | ex p hp => simp only [sub, trueAt, hp, reval_lift]

theorem Formula.weaken_true (p : Formula) (ρ : Nat → M) (x : M) :
    p.weaken.trueAt w (push x ρ) ↔ p.trueAt w ρ :=
  p.sub_true w (push x ρ) shift

theorem Formula.inst_true (p : Formula) (ρ : Nat → M) (t : T) :
    (p.inst t).trueAt w ρ ↔ p.trueAt w (push (t.val w ρ) ρ) := by
  unfold inst
  rw [sub_true]
  have e : reval w ρ (push t T.v) = push (t.val w ρ) ρ := by
    funext i; cases i <;> rfl
  rw [e]

/-- Each variable in a pure formula gets a projection or a parameter. -/
def Allowed {n : Nat} (f : Ctx M n → Nat → M) : Prop :=
  ∀ i, Term n (fun ρ => f ρ i)

theorem Allowed.under {n} {f : Ctx M n → Nat → M} (h : Allowed f) :
    Allowed (n := n+1) (fun ρ => push ρ.1 (f ρ.2)) := by
  intro i
  cases i with
  | zero => exact Term.here
  | succ i => exact Term.up (h i)

theorem T.term {n} {f : Ctx M n → Nat → M} (h : Allowed f) (t : T) :
    Term n (fun ρ => t.val w (f ρ)) := by
  cases t with
  | v i => exact h i
  | s => exact Term.param w.S

/-- Crucially, the graph constructor cannot be used in this translation. -/
theorem Formula.definable (p : Formula) (hp : p.pure)
    {n} {f : Ctx M n → Nat → M} (h : Allowed f) :
    Pure w.B n (fun ρ => p.trueAt w (f ρ)) := by
  induction p generalizing n with
  | bot =>
    have he : (fun _ : Ctx M n => False) = (fun _ => ¬w.S = w.S) := by
      funext ρ; apply propext; simp
    change Pure w.B n (fun _ => False)
    rw [he]
    exact .neg (.eq (.param w.S) (.param w.S))
  | graph => exact False.elim hp
  | eq x y => exact Pure.eq (x.term w h) (y.term w h)
  | mem x y => exact Pure.mem (x.term w h) (y.term w h)
  | conj p q ip iq => exact Pure.and (ip hp.1 h) (iq hp.2 h)
  | disj p q ip iq => exact Pure.or (ip hp.1 h) (iq hp.2 h)
  | imp p q ip iq => exact Pure.imp (ip hp.1 h) (iq hp.2 h)
  | bi p q ip iq => exact Pure.iff (ip hp.1 h) (iq hp.2 h)
  | all p ip =>
      exact Pure.all (p := fun x ρ => p.trueAt w (push x (f ρ))) (ip hp h.under)
  | ex p ip =>
      exact Pure.ex (p := fun x ρ => p.trueAt w (push x (f ρ))) (ip hp h.under)

end ZFF.FOL
