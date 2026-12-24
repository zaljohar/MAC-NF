import Mathlib.Logic.Godel.GodelBetaFunction

/-!
# Arithmetic coding of finite tables

The two components are kept separate so that the arithmetic verifier needs
only addition and multiplication. The encoding of a standard finite table
uses Mathlib's Chinese remainder construction. The bound on the quotient
comes from ordinary natural number division.
-/

namespace ProofCoding

def beta (a b i : ℕ) : ℕ := a % (1 + (i + 1) * b)

/-- A concrete pair of codes for a standard list. -/
def tableCode (xs : List ℕ) : ℕ × ℕ := Nat.unpair (Nat.unbeta xs)

theorem beta_table (xs : List ℕ) (i : ℕ) (h : i < xs.length) :
    beta (tableCode xs).1 (tableCode xs).2 i = xs[i] := by
  unfold beta tableCode
  rw [Nat.add_comm 1]
  exact Nat.beta_unbeta_coe xs ⟨i,h⟩

theorem beta_exists (f : ℕ → ℕ) (n : ℕ) :
    ∃ a b : ℕ, ∀ i, i < n → beta a b i = f i := by
  let xs := List.ofFn (fun i : Fin n => f i.val)
  refine ⟨(tableCode xs).1, (tableCode xs).2, ?_⟩
  intro i hi
  have len : i < xs.length := by simpa only [xs, List.length_ofFn] using hi
  rw [beta_table xs i len]
  unfold xs
  rw [List.getElem_ofFn]

theorem beta_le (a b i : ℕ) : beta a b i ≤ a :=
  Nat.mod_le _ _

theorem beta_lt (a b i : ℕ) : beta a b i < 1 + (i + 1) * b :=
  Nat.mod_lt _ (Nat.add_pos_left Nat.zero_lt_one _)

/-- Arithmetic graph of the decoder, with a bounded quotient. -/
theorem beta_iff_bounded (a b i r : ℕ) :
    beta a b i = r ↔ ∃ q : ℕ, q ≤ a ∧
      a = q * (1 + (i + 1) * b) + r ∧ r < 1 + (i + 1) * b := by
  constructor
  · rintro rfl
    let d := 1 + (i + 1) * b
    exact ⟨a / d, Nat.div_le_self _ _, (Nat.div_add_mod' a d).symm, beta_lt a b i⟩
  · rintro ⟨q,_,e,lt⟩
    unfold beta
    rw [e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lt]

theorem beta_iff (a b i r : ℕ) :
    beta a b i = r ↔ ∃ q : ℕ,
      a = q * (1 + (i + 1) * b) + r ∧ r < 1 + (i + 1) * b := by
  constructor
  · intro h
    obtain ⟨q,_,e,lt⟩ := (beta_iff_bounded a b i r).mp h
    exact ⟨q,e,lt⟩
  · rintro ⟨q,e,lt⟩
    unfold beta
    rw [e, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt lt]

theorem beta_iff_bounds (a b i r : ℕ) :
    beta a b i = r ↔ r ≤ a ∧ ∃ q : ℕ, q ≤ a ∧
      a = q * (1 + (i + 1) * b) + r ∧ r < 1 + (i + 1) * b := by
  rw [← beta_iff_bounded]
  exact ⟨fun e => ⟨e ▸ beta_le a b i, e⟩, And.right⟩

/-- There is exactly one possible output of the bounded arithmetic test. -/
theorem beta_output_unique (a b i : ℕ) :
    ∃! r : ℕ, r ≤ a ∧ ∃ q : ℕ, q ≤ a ∧
      a = q * (1 + (i + 1) * b) + r ∧ r < 1 + (i + 1) * b :=
  ⟨beta a b i, (beta_iff_bounds _ _ _ _).mp rfl,
    fun r hr => ((beta_iff_bounds a b i r).mpr hr).symm⟩

end ProofCoding
