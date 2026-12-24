import ProofCoding.HornBase
import ArithmeticBarrier.Macro

/-!
# A compiler into the specific arithmetic language of the obstruction

The auxiliary register language is only a way to build syntax. Quantifiers
compile to guarded universals or their negations. In particular a test for
a cell of a sequence uses bounded arithmetic, including its quotient.
-/

namespace ProofCoding
open FirstOrder Language
open BoffaF.Obstruction.PA BoffaF.Obstruction.PA.Macro

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

inductive Code where
  | bot
  | eq (x y : Expr)
  | lt (x y : Expr)
  | row (a b i r : Expr)
  | imp (φ ψ : Code)
  | all (i : ℕ) (bound : Expr) (φ : Code)

namespace Code

def eval (v : ℕ → ℕ) : Code → Prop
  | .bot => False
  | .eq x y => Expr.eval v x = Expr.eval v y
  | .lt x y => Expr.eval v x < Expr.eval v y
  | .row a b i r => beta (Expr.eval v a) (Expr.eval v b) (Expr.eval v i) = Expr.eval v r
  | .imp φ ψ => eval v φ → eval v ψ
  | .all i bound φ => ∀ x ≤ Expr.eval v bound, eval (Function.update v i x) φ

def neg (φ : Code) : Code := φ.imp .bot
def conj (φ ψ : Code) : Code := (φ.imp ψ.neg).neg
def disj (φ ψ : Code) : Code := φ.neg.imp ψ
def ex (i : ℕ) (b : Expr) (φ : Code) : Code := (Code.all i b φ.neg).neg

theorem eval_neg (v : ℕ → ℕ) (φ : Code) : eval v φ.neg ↔ ¬ eval v φ := by
  simp only [neg,eval] <;> rfl

theorem eval_conj (v : ℕ → ℕ) (φ ψ : Code) :
    eval v (φ.conj ψ) ↔ eval v φ ∧ eval v ψ := by
  classical
  simp only [conj,eval_neg,eval]
  tauto

theorem eval_disj (v : ℕ → ℕ) (φ ψ : Code) :
    eval v (φ.disj ψ) ↔ eval v φ ∨ eval v ψ := by
  classical
  simp only [disj,eval,eval_neg]
  tauto

theorem eval_ex (v : ℕ → ℕ) (i : ℕ) (b : Expr) (φ : Code) :
    eval v (ex i b φ) ↔ ∃ x ≤ Expr.eval v b, eval (Function.update v i x) φ := by
  classical
  simp only [ex,eval_neg,eval]
  constructor
  · intro h
    by_contra no
    exact h (fun x hx a => no ⟨x,hx,a⟩)
  · rintro ⟨x,hx,a⟩ h
    exact h x hx a

end Code

namespace Build

abbrev T (α : Type) (k : ℕ) := lang.Term (α ⊕ Fin k)
abbrev F (α : Type) (k : ℕ) := lang.BoundedFormula α k

variable {α : Type} {k : ℕ}

def val (v : α → ℕ) (w : Fin k → ℕ) (t : T α k) :=
  t.realize (Sum.elim v w)

def up (t : T α k) : T α (k+1) := t.relabel (Sum.map id Fin.castSucc)
def last : T α (k+1) := .var (.inr (Fin.last k))
def be (t : T α k) (φ : F α (k+1)) : F α k :=
  ((leGuard t).imp φ.not).all.not

theorem bneg {φ : F α k} (h : BoundedMatrix φ) : BoundedMatrix φ.not :=
  .imp h (.qf .falsum)

theorem band {φ ψ : F α k} (h : BoundedMatrix φ) (g : BoundedMatrix ψ) :
    BoundedMatrix (φ ⊓ ψ) :=
  bneg (.imp h (bneg g))

theorem bbe (t : T α k) {φ : F α (k+1)} (h : BoundedMatrix φ) :
    BoundedMatrix (be t φ) :=
  bneg (.ball t (bneg h))

theorem be_iff (t : T α k) (φ : F α (k+1)) (v : α → ℕ) (w : Fin k → ℕ) :
    (be t φ).Realize v w ↔ ∃ x ≤ val v w t, φ.Realize v (Fin.snoc w x) := by
  classical
  simp only [be, BoundedFormula.realize_not, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, guard_nat]
  constructor
  · intro h
    by_contra no
    apply h
    rintro x ⟨y,hy⟩ a
    exact no ⟨x, Nat.le.intro hy, a⟩
  · rintro ⟨x,hx,a⟩ h
    exact h x (Nat.le.dest hx) a

theorem val_last (v : α → ℕ) (w : Fin k → ℕ) (x : ℕ) :
    val v (Fin.snoc w x) last = x :=
  Fin.snoc_last (α := fun _ => ℕ) x w

theorem val_up (t : T α k) (v : α → ℕ) (w : Fin k → ℕ) (x : ℕ) :
    val v (Fin.snoc w x) (up t) = val v w t := by
  unfold val up
  rw [Term.realize_relabel]
  have e : Sum.elim v (Fin.snoc w x) ∘ Sum.map id Fin.castSucc = Sum.elim v w := by
    funext i
    cases i with
    | inl => rfl
    | inr => simp
  rw [e]

theorem val_num (n : ℕ) (v : α → ℕ) (w : Fin k → ℕ) :
    val v w (Naming.num n) = n := Naming.num_nat _ n

theorem val_add (v : α → ℕ) (w : Fin k → ℕ) (x y : T α k) :
    val v w (plus x y) = val v w x + val v w y := rfl

theorem val_mul (v : α → ℕ) (w : Fin k → ℕ) (x y : T α k) :
    val v w (times x y) = val v w x * val v w y := rfl

theorem val_s (v : α → ℕ) (w : Fin k → ℕ) (x : T α k) :
    val v w (s x) = val v w x + 1 := rfl

theorem eq_iff (t u : T α k) (v : α → ℕ) (w : Fin k → ℕ) :
    (t.bdEqual u).Realize v w ↔ val v w t = val v w u :=
  BoundedFormula.realize_bdEqual _ _

def less (x y : T α k) : F α k :=
  be y ((s (plus (up x) last)).bdEqual (up y))

theorem bless (x y : T α k) : BoundedMatrix (less x y) :=
  bbe y (.qf (.of_isAtomic (.equal _ _)))

theorem less_iff (x y : T α k) (v : α → ℕ) (w : Fin k → ℕ) :
    (less x y).Realize v w ↔ val v w x < val v w y := by
  simp only [less, be_iff, eq_iff, val_s, val_add, val_up, val_last]
  constructor
  · rintro ⟨d,_,e⟩
    omega
  · intro h
    exact ⟨val v w y - val v w x - 1,by omega,by omega⟩

def row (a b i r : T α k) : F α k :=
  let d := plus (Naming.num 1) (times (s i) b)
  be a (((up a).bdEqual (plus (times last (up d)) (up r))) ⊓ less (up r) (up d))

theorem brow (a b i r : T α k) : BoundedMatrix (row a b i r) :=
  bbe a (band (.qf (.of_isAtomic (.equal _ _))) (bless _ _))

theorem row_iff (a b i r : T α k) (v : α → ℕ) (w : Fin k → ℕ) :
    (row a b i r).Realize v w ↔ beta (val v w a) (val v w b) (val v w i) = val v w r := by
  simp only [row, be_iff, BoundedFormula.realize_inf, eq_iff, less_iff, val_add, val_mul,
    val_up, val_last, val_num, val_s]
  exact (beta_iff_bounded _ _ _ _).symm

def term (ρ : ℕ → T α k) : Expr → T α k
  | .lit n => Naming.num n
  | .var i => ρ i
  | .pair x y =>
      let t := plus (term ρ x) (term ρ y)
      s (plus (times t t) (term ρ x))
  | .add x y => plus (term ρ x) (term ρ y)
  | .mul x y => times (term ρ x) (term ρ y)

theorem term_iff (ρ : ℕ → T α k) (e : Expr) (v : α → ℕ) (w : Fin k → ℕ) :
    val v w (term ρ e) = Expr.eval (val v w ∘ ρ) e := by
  induction e <;> simp only [term,Expr.eval,val_add,val_mul,val_num,val_s,join,
    Function.comp_apply, *]

def bind (i : ℕ) (ρ : ℕ → T α k) : ℕ → T α (k+1) :=
  Function.update (up ∘ ρ) i last

theorem bind_eval (i : ℕ) (ρ : ℕ → T α k) (v : α → ℕ) (w : Fin k → ℕ) (x : ℕ) :
    val v (Fin.snoc w x) ∘ bind i ρ = Function.update (val v w ∘ ρ) i x := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [Function.comp_apply,bind,Function.update_self,val_last]
  · simp only [Function.comp_apply,bind,Function.update_of_ne e,val_up]

def compile : Code → ∀ {n : ℕ}, (ℕ → T α n) → F α n
  | .bot, _, _ => ⊥
  | .eq x y, _, ρ => (term ρ x).bdEqual (term ρ y)
  | .lt x y, _, ρ => less (term ρ x) (term ρ y)
  | .row a b i r, _, ρ => row (term ρ a) (term ρ b) (term ρ i) (term ρ r)
  | .imp φ ψ, _, ρ => (compile φ ρ).imp (compile ψ ρ)
  | .all i b φ, _, ρ => ((leGuard (term ρ b)).imp (compile φ (bind i ρ))).all

theorem bounded (c : Code) (ρ : ℕ → T α k) : BoundedMatrix (compile c ρ) := by
  induction c generalizing k with
  | bot => exact .qf .falsum
  | eq => exact .qf (.of_isAtomic (.equal _ _))
  | lt => exact bless _ _
  | row => exact brow _ _ _ _
  | imp _ _ ip iq => exact .imp (ip ρ) (iq ρ)
  | all i b _ ih => exact .ball (term ρ b) (ih (bind i ρ))

theorem compile_iff (c : Code) (ρ : ℕ → T α k) (v : α → ℕ) (w : Fin k → ℕ) :
    (compile c ρ).Realize v w ↔ c.eval (val v w ∘ ρ) := by
  induction c generalizing k with
  | bot => exact BoundedFormula.realize_bot
  | eq => simp only [compile,eq_iff,term_iff,Code.eval]
  | lt => simp only [compile,less_iff,term_iff,Code.eval]
  | row => simp only [compile,row_iff,term_iff,Code.eval]
  | imp φ ψ ip iq =>
    simp only [compile,BoundedFormula.realize_imp,ip,iq,Code.eval]
  | all i b φ ih =>
    rw [compile, BoundedFormula.realize_all, Code.eval]
    apply forall_congr'
    intro x
    rw [BoundedFormula.realize_imp, guard_nat, ih, bind_eval]
    have he : (∃ y, x + y = (term ρ b).realize (Sum.elim v w)) ↔
        x ≤ Expr.eval (val v w ∘ ρ) b := by
      rw [← term_iff ρ b v w]
      exact ⟨fun ⟨y,e⟩ => Nat.le.intro e, Nat.le.dest⟩
    exact imp_congr he Iff.rfl

end Build
end ProofCoding
