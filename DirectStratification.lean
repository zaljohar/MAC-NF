import DirectComprehension

/-!
# Bridge from ordinary type stratification to the native reverse-height compiler

The direct compiler uses heights because a variable at lower NF type must be
raised by more singleton operations.  This file starts with the conventional
forward typing rule

    x_i ∈ x_j  ==>  type(i) + 1 = type(j)

and computes a finite reverse-height assignment by subtracting each occurring
type from the maximum type among the finitely many available variable slots.
-/

universe u

namespace DirectStratification

open FiveAxiomBasis
open DirectCompiler
open DirectComprehension

variable {α : Type u} (M : Basis α)

/-- Conventional (forward) natural-number stratification. -/
def ForwardStratified (ty : Nat → Nat) : Formula → Prop
  | .eq i j => ty i = ty j
  | .mem i j => ty j = ty i + 1
  | .neg φ => ForwardStratified ty φ
  | .conj φ ψ => ForwardStratified ty φ ∧ ForwardStratified ty ψ
  | .ex _ φ => ForwardStratified ty φ

/-- Maximum assigned type among the first `n` variable slots. -/
def MaxType (ty : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.max (MaxType ty n) (ty n)

 theorem type_le_maxType (ty : Nat → Nat) {n i : Nat} (hi : i < n) :
    ty i ≤ MaxType ty n := by
  induction n with
  | zero =>
      exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
      rw [MaxType]
      have hle : i ≤ n := Nat.le_of_lt_succ (by simpa using hi)
      by_cases hin : i = n
      · subst i
        exact Nat.le_max_right _ _
      · have hlt : i < n := Nat.lt_of_le_of_ne hle hin
        exact Nat.le_trans (ih hlt) (Nat.le_max_left _ _)

/-- Reverse height associated with a conventional type assignment on `n`
    finite variable slots. -/
def ReverseHeight (ty : Nat → Nat) (n i : Nat) : Nat :=
  MaxType ty n - ty i

 theorem reverse_mem_step (ty : Nat → Nat) (N i j : Nat)
    (hi : ty i ≤ N) (hj : ty j ≤ N)
    (hij : ty j = ty i + 1) :
    N - ty i = (N - ty j) + 1 := by
  apply Nat.add_right_cancel
  calc
    (N - ty i) + ty i = N := Nat.sub_add_cancel hi
    _ = (N - ty j) + ty j := (Nat.sub_add_cancel hj).symm
    _ = (N - ty j) + (ty i + 1) := by rw [hij]
    _ = ((N - ty j) + ty i) + 1 := by rw [Nat.add_assoc]
    _ = ((N - ty j) + 1) + ty i := Nat.add_right_comm _ _ _

/-- Every conventional stratification of a formula over the first `n` slots
    yields the reverse-height stratification required by the direct compiler. -/
theorem forward_to_reverse (ty : Nat → Nat) (n : Nat) (φ : Formula)
    (hVars : VarsLt n φ)
    (hForward : ForwardStratified ty φ) :
    Stratified (ReverseHeight ty n) φ := by
  induction φ with
  | eq i j =>
      rcases hVars with ⟨hi, hj⟩
      rw [Stratified, ReverseHeight, ReverseHeight, hForward]
  | mem i j =>
      rcases hVars with ⟨hi, hj⟩
      rw [Stratified, ReverseHeight, ReverseHeight]
      exact reverse_mem_step ty (MaxType ty n) i j
        (type_le_maxType ty hi) (type_le_maxType ty hj) hForward
  | neg φ ih =>
      exact ih hVars hForward
  | conj φ ψ ihφ ihψ =>
      rcases hVars with ⟨hvφ, hvψ⟩
      rcases hForward with ⟨hsφ, hsψ⟩
      exact ⟨ihφ hvφ hsφ, ihψ hvψ hsψ⟩
  | ex i φ ih =>
      exact ih hVars.2 hForward

/-- **Endpoint in the conventional stratification language.**

Every conventionally stratified formula with variables among `0,...,k+1`
has its one-variable comprehension set, with the other coordinates supplied as
parameters by `p`. -/
theorem direct_comprehension_from_forward_stratification
    (hExt : NonemptyExtensional M)
    (ty : Nat → Nat) (k skip : Nat) (hskip : skip < k + 2)
    (φ : Formula) (p : Nat → α)
    (hVars : VarsLt (k + 2) φ)
    (hForward : ForwardStratified ty φ) :
    ∃ A : α, ∀ a : α,
      M.mem a A ↔ Eval M φ (Update p skip a) := by
  let h : Nat → Nat := ReverseHeight ty (k + 2)
  have hStrat : Stratified h φ := by
    exact forward_to_reverse ty (k + 2) φ hVars hForward
  exact direct_stratified_comprehension M hExt h k skip hskip φ p hVars hStrat

end DirectStratification
