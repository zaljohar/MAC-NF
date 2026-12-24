import ProofCoding.Internal

/-!
# Numerals, pairs and remainders in the arithmetic reduct

Pair order is proved using separation of consecutive squares. Existence
of a residue is an induction on the internal dividend with all other
parameters fixed. Neither argument treats an internal number as a
standard finite iteration.
-/

namespace ProofCoding.Internal
open FirstOrder Language
open BoffaF.Obstruction BoffaF.Obstruction.PA
open NatIn

noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (D : BM)

theorem numeral_strictMono : StrictMono (numeral D) :=
  strictMono_nat_of_lt_succ fun n => by
    rw [numeral]
    exact (clock D).advance _

theorem numeral_lt (i j : ℕ) : numeral D i < numeral D j ↔ i < j :=
  (numeral_strictMono D).lt_iff_lt

theorem numeral_le (i j : ℕ) : numeral D i ≤ numeral D j ↔ i ≤ j :=
  (numeral_strictMono D).le_iff_le

theorem add_numeral (x y : ℕ) :
    add D (numeral D x) (numeral D y) = numeral D (x+y) :=
  (numeral_add D x y).symm

theorem mul_numeral (x y : ℕ) :
    mul D (numeral D x) (numeral D y) = numeral D (x*y) :=
  (numeral_mul D x y).symm

theorem succ_numeral (x : ℕ) : succ D (numeral D x) = numeral D (x+1) := rfl

theorem pair_numeral (x y : ℕ) :
    pair D (numeral D x) (numeral D y) = numeral D (join x y) := by
  simp only [pair,add_numeral,mul_numeral,succ_numeral,join]

theorem expr_numeral (v : ℕ → ℕ) (e : Expr) :
    expr D (numeral D ∘ v) e = numeral D (Expr.eval v e) := by
  induction e <;> simp only [expr,Expr.eval,Function.comp_apply,pair_numeral,
    add_numeral,mul_numeral, *]

theorem zero_mul (i : NatIn D) : mul D (clock D).zero i = (clock D).zero := by
  refine arith_eq_ind D (times z (indexTerm D)) z
    (fun k => mul D (clock D).zero k = (clock D).zero)
    (fun _ => Iff.rfl) (mul_zero D _) ?_ i
  intro k hk
  rw [mul_succ,add_zero,hk]

theorem mul_comm (x i : NatIn D) : mul D x i = mul D i x := by
  refine arith_eq_ind D (times (parameterTerm D x) (indexTerm D))
    (times (indexTerm D) (parameterTerm D x))
    (fun k => mul D x k = mul D k x) (fun _ => Iff.rfl) ?_ ?_ i
  · rw [mul_zero,zero_mul]
  · intro k hk
    rw [mul_succ,succ_mul,hk]

theorem mul_both {x y u v : NatIn D} (h : x ≤ y) (k : u ≤ v) :
    mul D x u ≤ mul D y v := by
  refine (mul_mono D h u).trans ?_
  rw [mul_comm D y u,mul_comm D y v]
  exact mul_mono D k y

theorem le_square (x : NatIn D) : x ≤ mul D x x := by
  rcases lt_or_eq_of_le (NatIn.zero_le x) with h | eq
  · have e := mul_mono D ((succ_le D _ _).mpr h) x
    rw [succ_mul,zero_mul,zero_add] at e
    exact e
  · rw [← eq]
    exact NatIn.zero_le _

theorem lt_pair_left (x y : NatIn D) : x < pair D x y :=
  (lt_succ D _ _).mpr (le_add_left D _ _)

theorem lt_pair_right (x y : NatIn D) : y < pair D x y :=
  (lt_succ D _ _).mpr ((le_add_left D x y).trans
    ((le_square D _).trans (le_add_right D _ _)))

theorem le_pair_left (x y : NatIn D) : x ≤ pair D x y := (lt_pair_left D x y).le
theorem le_pair_right (x y : NatIn D) : y ≤ pair D x y := (lt_pair_right D x y).le

theorem pair_ne_zero (x y : NatIn D) : pair D x y ≠ (clock D).zero :=
  ne_of_gt ((NatIn.zero_le x).trans_lt (lt_pair_left D x y))

private theorem between_squares {x y : NatIn D} (h : x < y) :
    add D (mul D x x) x < mul D y y := by
  have k := (succ_le D x y).mpr h
  have step := add_strict D (mul D (succ D x) x)
    ((lt_succ D _ _).mpr (NatIn.zero_le x))
  rw [add_zero,← mul_succ] at step
  rw [← succ_mul]
  exact step.trans_le (mul_both D k k)

theorem pair_lt_of_sum_lt {x y u v : NatIn D} (h : add D x y < add D u v) :
    pair D x y < pair D u v := by
  unfold pair
  apply (lt_succ D _ _).mpr
  apply (succ_le D _ _).mpr
  exact ((add_mono D _ (le_add_right D x y)).trans_lt
    (between_squares D h)).trans_le (le_add_right D _ _)

theorem pair_eq {x y u v : NatIn D} :
    pair D x y = pair D u v ↔ x = u ∧ y = v := by
  constructor
  · intro e
    have same : add D x y = add D u v := le_antisymm
      (le_of_not_gt fun h => (pair_lt_of_sum_lt D h).ne e.symm)
      (le_of_not_gt fun h => (pair_lt_of_sum_lt D h).ne e)
    have inject (a : NatIn D) : Function.Injective (add D a) :=
      (show StrictMono (add D a) from fun _ _ h => add_strict D a h).injective
    have cancel : Function.Injective (succ D) := NatIn.next_injective D
    unfold pair at e
    have es := cancel e
    rw [same] at es
    have xu : x = u := inject _ es
    subst u
    exact ⟨rfl,inject _ same⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem divisor_pos (b i : NatIn D) : (clock D).zero < divisor D b i :=
  ((clock D).advance (clock D).zero).trans_le (le_add_right D (numeral D 1) _)

private def hasRow (b i : NatIn D) : Build.F (NatIn D) 1 :=
  Build.be (indexTerm D)
    (Build.row (Build.up (indexTerm D)) (Build.up (parameterTerm D b))
      (Build.up (parameterTerm D i)) Build.last)

private theorem hasRow_iff (b i a : NatIn D) :
    (hasRow D b i).Realize id ![a] ↔ ∃ r, beta D a b i r := by
  simp only [hasRow,be_iff,row_iff,val_last,val_up]
  change (∃ r ≤ a, beta D a b i r) ↔ _
  exact ⟨fun ⟨r,_,h⟩ => ⟨r,h⟩,fun ⟨r,h⟩ => ⟨r,beta_bound D h,h⟩⟩

theorem beta_exists (a b i : NatIn D) : ∃ r, beta D a b i r := by
  refine formula_induction D id (hasRow D b i) (fun t => ∃ r, beta D t b i r)
    (hasRow_iff D b i) ?_ ?_ a
  · refine ⟨(clock D).zero,(clock D).zero,le_rfl,?_,divisor_pos D b i⟩
    rw [zero_mul,add_zero]
  · rintro t ⟨r,q,hq,e,lt⟩
    rcases lt_or_eq_of_le ((succ_le D _ _).mpr lt) with h | h
    · refine ⟨succ D r,q,hq.trans ((clock D).advance t).le,?_,h⟩
      rw [add_succ,e]
    · refine ⟨(clock D).zero,succ D q,succ_mono D hq,?_,divisor_pos D b i⟩
      rw [add_zero,succ_mul]
      exact (congrArg (succ D) e).trans
        ((add_succ D _ _).symm.trans (congrArg (add D _) h))

theorem beta_total (a b i : NatIn D) : ∃! r, beta D a b i r := by
  obtain ⟨r,hr⟩ := beta_exists D a b i
  exact ⟨r,hr,fun _ hx => beta_unique D hx hr⟩

theorem beta_numeral (a b i r : ℕ) :
    beta D (numeral D a) (numeral D b) (numeral D i) (numeral D r) ↔
      ProofCoding.beta a b i = r := by
  have forward (t : ℕ) (h : ProofCoding.beta a b i = t) :
      beta D (numeral D a) (numeral D b) (numeral D i) (numeral D t) := by
    obtain ⟨q,hq,e,hlt⟩ := (ProofCoding.beta_iff_bounded a b i t).mp h
    refine ⟨numeral D q,(numeral_le D _ _).mpr hq,?_,?_⟩
    · simp only [divisor,succ_numeral,mul_numeral,add_numeral]
      exact congrArg (numeral D) e
    · simp only [divisor,succ_numeral,mul_numeral,add_numeral,numeral_lt]
      exact hlt
  exact ⟨fun h => numeral_injective D (beta_unique D (forward _ rfl) h),forward r⟩

end
end ProofCoding.Internal
