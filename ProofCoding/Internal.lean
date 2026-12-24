import ProofCoding.Horn
import ProofCoding.Rows

/-!
# The compiled verifier in an arbitrary source model

Only the syntax of an expression or a rule is an external finite object
in this interpretation. Registers, line numbers, bounds, quotients and
remainders range over the entire internal omega of the structure.
-/

namespace ProofCoding.Internal
open FirstOrder Language
open BoffaF.Obstruction BoffaF.Obstruction.PA
open NatIn

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (D : BM)

def add (x y : NatIn D) := (addition D).run x y
def mul (x y : NatIn D) := (multiplication D).run x y
def succ (x : NatIn D) := (clock D).next x

def pair (x y : NatIn D) : NatIn D :=
  succ D (add D (mul D (add D x y) (add D x y)) x)

def divisor (b i : NatIn D) := add D (numeral D 1) (mul D (succ D i) b)

def beta (a b i r : NatIn D) : Prop :=
  ∃ q ≤ a, a = add D (mul D q (divisor D b i)) r ∧ r < divisor D b i

def expr (v : ℕ → NatIn D) : Expr → NatIn D
  | .var i => v i
  | .lit n => numeral D n
  | .pair x y => pair D (expr v x) (expr v y)
  | .add x y => add D (expr v x) (expr v y)
  | .mul x y => mul D (expr v x) (expr v y)

def eval (v : ℕ → NatIn D) : Code → Prop
  | .bot => False
  | .eq x y => expr D v x = expr D v y
  | .lt x y => expr D v x < expr D v y
  | .row a b i r => beta D (expr D v a) (expr D v b) (expr D v i) (expr D v r)
  | .imp φ ψ => eval v φ → eval v ψ
  | .all i b φ => ∀ x ≤ expr D v b, eval (Function.update v i x) φ

theorem eval_neg (v : ℕ → NatIn D) (φ : Code) :
    eval D v φ.neg ↔ ¬ eval D v φ := by
  simp only [Code.neg,eval] <;> rfl

theorem eval_conj (v : ℕ → NatIn D) (φ ψ : Code) :
    eval D v (φ.conj ψ) ↔ eval D v φ ∧ eval D v ψ := by
  classical
  simp only [Code.conj,eval_neg,eval]
  tauto

theorem eval_disj (v : ℕ → NatIn D) (φ ψ : Code) :
    eval D v (φ.disj ψ) ↔ eval D v φ ∨ eval D v ψ := by
  classical
  simp only [Code.disj,eval,eval_neg]
  tauto

theorem eval_ex (v : ℕ → NatIn D) (i : ℕ) (b : Expr) (φ : Code) :
    eval D v (Code.ex i b φ) ↔ ∃ x ≤ expr D v b, eval D (Function.update v i x) φ := by
  classical
  simp only [Code.ex,eval_neg,eval]
  constructor
  · intro h
    by_contra no
    exact h (fun x hx a => no ⟨x,hx,a⟩)
  · rintro ⟨x,hx,a⟩ h
    exact h x hx a

/-! ## Elementary arithmetic on the whole internal domain -/

theorem add_zero (x : NatIn D) : add D x (clock D).zero = x :=
  (addition D).run_zero x

theorem add_succ (x y : NatIn D) : add D x (succ D y) = succ D (add D x y) :=
  (addition D).run_next x y

theorem mul_zero (x : NatIn D) : mul D x (clock D).zero = (clock D).zero :=
  (multiplication D).run_zero x

theorem mul_succ (x y : NatIn D) : mul D x (succ D y) = add D (mul D x y) x :=
  (multiplication D).run_next x y

theorem succ_le (x y : NatIn D) : succ D x ≤ y ↔ x < y :=
  NatIn.next_le_iff x y

theorem lt_succ (x y : NatIn D) : x < succ D y ↔ x ≤ y :=
  NatIn.lt_next_iff x y

theorem succ_mono {x y : NatIn D} (h : x ≤ y) : succ D x ≤ succ D y :=
  (succ_le D _ _).mpr ((lt_succ D _ _).mpr h)

/-- Induction is applied only to a predicate identified with an arithmetic
formula. Arbitrary predicates on a nonstandard model need not admit it. -/
theorem formula_induction {α : Type} (v : α → NatIn D)
    (φ : lang.BoundedFormula α 1) (P : NatIn D → Prop)
    (meaning : ∀ i, φ.Realize v ![i] ↔ P i)
    (base : P (clock D).zero) (step : ∀ i, P i → P (succ D i)) (i : NatIn D) : P i := by
  obtain ⟨R,hd,hs⟩ := unary_bounded v φ
  have eq (j : NatIn D) : R j.val ↔ P j := (hs j).trans (meaning j)
  refine (eq i).mp (NatIn.inductionOn R hd ((eq _).mpr base) ?_ i)
  exact fun j hj => (eq _).mpr (step j ((eq _).mp hj))

abbrev IndTerm := Build.T (NatIn D) 1
def parameterTerm (x : NatIn D) : IndTerm D := .var (.inl x)
def indexTerm : IndTerm D := .var (.inr 0)

theorem arith_le_ind (a b : IndTerm D) (P : NatIn D → Prop)
    (meaning : ∀ i, a.realize (Sum.elim id ![i]) ≤ b.realize (Sum.elim id ![i]) ↔ P i)
    (base : P (clock D).zero) (step : ∀ i, P i → P (succ D i)) (i : NatIn D) : P i :=
  formula_induction D id (Rows.leT a b) P
    (fun j => (Rows.leT_model (D := D) id ![j] a b).trans (meaning j)) base step i

theorem arith_eq_ind (a b : IndTerm D) (P : NatIn D → Prop)
    (meaning : ∀ i, a.realize (Sum.elim id ![i]) = b.realize (Sum.elim id ![i]) ↔ P i)
    (base : P (clock D).zero) (step : ∀ i, P i → P (succ D i)) (i : NatIn D) : P i :=
  formula_induction D id (a.bdEqual b) P
    (fun j => (BoundedFormula.realize_bdEqual (v := id) (xs := ![j]) a b).trans (meaning j)) base step i

theorem le_add_left (x i : NatIn D) : i ≤ add D x i := by
  refine arith_le_ind D (indexTerm D) (plus (parameterTerm D x) (indexTerm D)) (fun k => k ≤ add D x k)
    (fun _ => Iff.rfl) (NatIn.zero_le _) ?_ i
  intro k hk
  rw [add_succ]
  exact succ_mono D hk

theorem le_add_right (x i : NatIn D) : x ≤ add D x i :=
  (Columns.gap _ _).mp ⟨i,rfl⟩

theorem less_graph (x y : NatIn D) :
    (∃ d ≤ y, succ D (add D x d) = y) ↔ x < y := by
  constructor
  · rintro ⟨d,_,rfl⟩
    exact (lt_succ D _ _).mpr (le_add_right D _ _)
  · intro h
    obtain ⟨u,rfl⟩ := (clock D).pred y (ne_of_gt ((NatIn.zero_le x).trans_lt h))
    obtain ⟨d,e⟩ := (Columns.gap x u).mpr ((lt_succ D x u).mp h)
    change add D x d = u at e
    subst u
    exact ⟨d,((lt_succ D _ _).mpr (le_add_left D x d)).le,rfl⟩

theorem zero_add (i : NatIn D) : add D (clock D).zero i = i := by
  refine arith_eq_ind D (plus z (indexTerm D)) (indexTerm D) (fun k => add D (clock D).zero k = k)
    (fun _ => Iff.rfl) (add_zero D _) ?_ i
  intro k hk
  rw [add_succ,hk]

theorem succ_add (x i : NatIn D) : add D (succ D x) i = succ D (add D x i) := by
  refine arith_eq_ind D (plus (s (parameterTerm D x)) (indexTerm D)) (s (plus (parameterTerm D x) (indexTerm D)))
    (fun k => add D (succ D x) k = succ D (add D x k))
    (fun _ => Iff.rfl) ?_ ?_ i
  · rw [add_zero,add_zero]
  · intro k hk
    rw [add_succ,add_succ,hk]

theorem add_assoc (x y i : NatIn D) :
    add D (add D x y) i = add D x (add D y i) := by
  refine arith_eq_ind D (plus (parameterTerm D (add D x y)) (indexTerm D))
    (plus (parameterTerm D x) (plus (parameterTerm D y) (indexTerm D)))
    (fun k => add D (add D x y) k = add D x (add D y k))
    (fun _ => Iff.rfl) ?_ ?_ i
  · rw [add_zero,add_zero]
  · intro k hk
    rw [add_succ,add_succ,add_succ,hk]

theorem add_comm (x i : NatIn D) : add D x i = add D i x := by
  refine arith_eq_ind D (plus (parameterTerm D x) (indexTerm D)) (plus (indexTerm D) (parameterTerm D x))
    (fun k => add D x k = add D k x) (fun _ => Iff.rfl) ?_ ?_ i
  · rw [add_zero,zero_add]
  · intro k hk
    rw [add_succ,succ_add,hk]

theorem add_mono (x : NatIn D) {u v : NatIn D} (h : u ≤ v) :
    add D x u ≤ add D x v := by
  obtain ⟨w,hw⟩ := (Columns.gap _ _).mpr h
  change add D u w = v at hw
  rw [← hw,← add_assoc]
  exact le_add_right D _ _

theorem add_strict (x : NatIn D) {u v : NatIn D} (h : u < v) :
    add D x u < add D x v := by
  have hi := add_mono D x ((succ_le D _ _).mpr h)
  rw [add_succ] at hi
  exact (succ_le D _ _).mp hi

theorem add_both {x y u v : NatIn D} (h : x ≤ y) (k : u ≤ v) :
    add D x u ≤ add D y v := by
  refine (add_mono D x k).trans ?_
  rw [add_comm D x v,add_comm D y v]
  exact add_mono D v h

theorem mul_mono {x y : NatIn D} (h : x ≤ y) (i : NatIn D) :
    mul D x i ≤ mul D y i := by
  refine arith_le_ind D (times (parameterTerm D x) (indexTerm D)) (times (parameterTerm D y) (indexTerm D))
    (fun k => mul D x k ≤ mul D y k) (fun _ => Iff.rfl) ?_ ?_ i
  · rw [mul_zero,mul_zero] <;> exact le_rfl
  · intro k hk
    rw [mul_succ,mul_succ]
    exact add_both D hk h

theorem succ_mul (x i : NatIn D) : mul D (succ D x) i = add D (mul D x i) i := by
  refine arith_eq_ind D (times (s (parameterTerm D x)) (indexTerm D))
    (plus (times (parameterTerm D x) (indexTerm D)) (indexTerm D))
    (fun k => mul D (succ D x) k = add D (mul D x k) k)
    (fun _ => Iff.rfl) ?_ ?_ i
  · rw [mul_zero,mul_zero,add_zero]
  · intro k hk
    rw [mul_succ,mul_succ,hk,add_succ,add_succ,add_assoc,add_assoc,add_comm D k x]

private theorem quotient_sep {u v r t d : NatIn D} (h : u < v) (k : r < d) :
    add D (mul D u d) r < add D (mul D v d) t := by
  have bound := mul_mono D ((succ_le D _ _).mpr h) d
  rw [succ_mul] at bound
  exact (add_strict D _ k).trans_le (bound.trans (le_add_right D _ _))

/-- Even at a nonstandard index two certified remainders coincide. -/
theorem beta_unique {a b i x y : NatIn D} (h : beta D a b i x) (k : beta D a b i y) :
    x = y := by
  obtain ⟨u,_,eu,hx⟩ := h
  obtain ⟨v,_,ev,hy⟩ := k
  have e := eu.symm.trans ev
  rcases lt_trichotomy u v with l | eq | r
  · exact ((quotient_sep D (t := y) l hx).ne e).elim
  · subst v
    exact (show StrictMono (add D (mul D u (divisor D b i))) from
      fun _ _ lt => add_strict D _ lt).injective e
  · exact ((quotient_sep D (t := x) r hy).ne e.symm).elim

theorem beta_bound {a b i r : NatIn D} (h : beta D a b i r) : r ≤ a := by
  obtain ⟨q,_,e,_⟩ := h
  rw [e]
  exact le_add_left D _ _

/-! ## Semantics of the compiler -/

variable {α : Type} {k : ℕ}

def val (v : α → NatIn D) (w : Fin k → NatIn D) (t : Build.T α k) :=
  t.realize (Sum.elim v w)

theorem be_iff (t : Build.T α k) (φ : Build.F α (k+1))
    (v : α → NatIn D) (w : Fin k → NatIn D) :
    (Build.be t φ).Realize v w ↔
      ∃ x ≤ val D v w t, φ.Realize v (Fin.snoc w x) := by
  classical
  simp only [Build.be,BoundedFormula.realize_not,BoundedFormula.realize_all,
    BoundedFormula.realize_imp,Macro.guard_model,Columns.gap]
  constructor
  · intro h
    by_contra no
    exact h (fun x hx a => no ⟨x,hx,a⟩)
  · rintro ⟨x,hx,a⟩ h
    exact h x hx a

theorem val_last (v : α → NatIn D) (w : Fin k → NatIn D) (x : NatIn D) :
    val D v (Fin.snoc w x) Build.last = x :=
  Fin.snoc_last (α := fun _ => NatIn D) x w

theorem val_up (t : Build.T α k) (v : α → NatIn D) (w : Fin k → NatIn D)
    (x : NatIn D) : val D v (Fin.snoc w x) (Build.up t) = val D v w t :=
  Rows.wk_val v w x t

theorem val_num (n : ℕ) (v : α → NatIn D) (w : Fin k → NatIn D) :
    val D v w (Naming.num n) = numeral D n :=
  Naming.num_model D _ n

theorem val_add (v : α → NatIn D) (w : Fin k → NatIn D) (x y : Build.T α k) :
    val D v w (plus x y) = add D (val D v w x) (val D v w y) := rfl

theorem val_mul (v : α → NatIn D) (w : Fin k → NatIn D) (x y : Build.T α k) :
    val D v w (times x y) = mul D (val D v w x) (val D v w y) := rfl

theorem val_s (v : α → NatIn D) (w : Fin k → NatIn D) (x : Build.T α k) :
    val D v w (s x) = succ D (val D v w x) := rfl

theorem eq_iff (t u : Build.T α k) (v : α → NatIn D) (w : Fin k → NatIn D) :
    (t.bdEqual u).Realize v w ↔ val D v w t = val D v w u :=
  BoundedFormula.realize_bdEqual _ _

theorem less_iff (x y : Build.T α k) (v : α → NatIn D) (w : Fin k → NatIn D) :
    (Build.less x y).Realize v w ↔ val D v w x < val D v w y := by
  simp only [Build.less,be_iff,eq_iff,val_s,val_add,val_up,val_last]
  exact less_graph D _ _

theorem row_iff (a b i r : Build.T α k) (v : α → NatIn D) (w : Fin k → NatIn D) :
    (Build.row a b i r).Realize v w ↔
      beta D (val D v w a) (val D v w b) (val D v w i) (val D v w r) := by
  simp only [Build.row,be_iff,BoundedFormula.realize_inf,eq_iff,less_iff,val_add,val_mul,
    val_up,val_last,val_num,val_s,beta,divisor]

theorem term_iff (ρ : ℕ → Build.T α k) (e : Expr)
    (v : α → NatIn D) (w : Fin k → NatIn D) :
    val D v w (Build.term ρ e) = expr D (val D v w ∘ ρ) e := by
  induction e <;> simp only [Build.term,expr,val_add,val_mul,val_num,val_s,pair,
    Function.comp_apply, *]

theorem bind_eval (i : ℕ) (ρ : ℕ → Build.T α k) (v : α → NatIn D)
    (w : Fin k → NatIn D) (x : NatIn D) :
    val D v (Fin.snoc w x) ∘ Build.bind i ρ = Function.update (val D v w ∘ ρ) i x := by
  funext j
  by_cases e : j = i
  · subst j
    simp only [Function.comp_apply,Build.bind,Function.update_self,val_last]
  · simp only [Function.comp_apply,Build.bind,Function.update_of_ne e,val_up]

theorem compile_iff (c : Code) (ρ : ℕ → Build.T α k)
    (v : α → NatIn D) (w : Fin k → NatIn D) :
    (Build.compile c ρ).Realize v w ↔ eval D (val D v w ∘ ρ) c := by
  induction c generalizing k with
  | bot => exact BoundedFormula.realize_bot
  | eq => simp only [Build.compile,eq_iff,term_iff,eval]
  | lt => simp only [Build.compile,less_iff,term_iff,eval]
  | row => simp only [Build.compile,row_iff,term_iff,eval]
  | imp φ ψ ip iq =>
    simp only [Build.compile,BoundedFormula.realize_imp,ip,iq,eval]
  | all i b φ ih =>
    rw [Build.compile,BoundedFormula.realize_all,eval]
    apply forall_congr'
    intro x
    rw [BoundedFormula.realize_imp,Macro.guard_model,Columns.gap,ih,bind_eval]
    rw [← term_iff D ρ b v w] <;> rfl

def env (x y p : NatIn D) : ℕ → NatIn D :=
  fun i => if i = 0 then x else if i = 1 then y else if i = 2 then p else numeral D 0

theorem check_iff (rules : List ProofCoding.Rule) (goal : ℕ) (p : NatIn D) :
    predHolds D (check rules goal) p ↔
      eval D (env D (numeral D 0) (numeral D 0) p) (Horn.program rules (.lit goal)) := by
  unfold predHolds check
  rw [compile_iff]
  have e : val D Empty.elim ![p] ∘
      (fun i : ℕ => if i = 2 then (.var (.inr 0) : Build.T Empty 1) else z) =
      env D (numeral D 0) (numeral D 0) p := by
    funext i
    by_cases hi : i = 0
    · subst i
      rfl
    by_cases hj : i = 1
    · subst i
      rfl
    by_cases hk : i = 2
    · subst i
      rfl
    · simp only [Function.comp_apply,env,if_neg hi,if_neg hj,if_neg hk] <;> rfl
  rw [e]

theorem checker_iff (rules : List ProofCoding.Rule) (query : Expr) (x y p : NatIn D) :
    (checker rules query).Realize ![x,y,p] ↔
      eval D (env D x y p) (Horn.program rules query) := by
  unfold Formula.Realize checker
  rw [compile_iff]
  have e : val D ![x,y,p] (default : Fin 0 → NatIn D) ∘
      (fun i : ℕ => if i = 0 then (.var (.inl 0) : Build.T (Fin 3) 0) else
        if i = 1 then .var (.inl 1) else if i = 2 then .var (.inl 2) else z) =
      env D x y p := by
    funext i
    by_cases hi : i = 0
    · subst i
      rfl
    by_cases hj : i = 1
    · subst i
      rfl
    by_cases hk : i = 2
    · subst i
      rfl
    · simp only [Function.comp_apply,env,if_neg hi,if_neg hj,if_neg hk] <;> rfl
  rw [e]

end
end ProofCoding.Internal
