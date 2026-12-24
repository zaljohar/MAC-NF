import BoffaF.Definitions
import Mathlib.Data.Nat.Pairing

/-!
Stratified relations in a model of the finite basis. A variable slot encodes
a type and a serial number. Fresh slots of every type are always available.
The only comprehension call in this file uses the direct unordered compiler.
-/

namespace BoffaF
open FiveAxiomBasis DirectCompiler DirectStratification

structure NF where
  A : Type
  N : Basis A
  ext : ∀ x y, (∀ z, N.mem z x ↔ N.mem z y) → x = y

namespace NF
variable (M : NF)

theorem neExt : NonemptyExtensional M.N :=
  fun x y _ h => M.ext x y h

def level (i : ℕ) : ℕ := (Nat.unpair i).1

theorem level_pair (n k : ℕ) : level (Nat.pair n k) = n := by
  simp [level, Nat.unpair_pair]

theorem fresh (n b : ℕ) : ∃ i, level i = n ∧ b < i :=
  ⟨Nat.pair n (b+1), level_pair _ _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.right_le_pair _ _)⟩

def Definable (P : (ℕ → M.A) → Prop) : Prop :=
  ∃ φ : Formula, ForwardStratified level φ ∧ ∀ ρ, Eval M.N φ ρ ↔ P ρ

namespace Definable
variable {M} {P Q : (ℕ → M.A) → Prop}

theorem changePred (h : M.Definable P) (e : ∀ ρ, P ρ ↔ Q ρ) : M.Definable Q := by
  obtain ⟨φ, t, v⟩ := h
  exact ⟨φ, t, fun ρ => (v ρ).trans (e ρ)⟩

theorem eq {i j : ℕ} (h : level i = level j) :
    M.Definable (fun ρ => ρ i = ρ j) :=
  ⟨.eq i j, h, fun _ => Iff.rfl⟩

theorem mem {i j : ℕ} (h : level j = level i + 1) :
    M.Definable (fun ρ => M.N.mem (ρ i) (ρ j)) :=
  ⟨.mem i j, h, fun _ => Iff.rfl⟩

theorem neg (h : M.Definable P) : M.Definable (fun ρ => ¬ P ρ) := by
  obtain ⟨φ, t, v⟩ := h
  exact ⟨.neg φ, t, fun ρ => not_congr (v ρ)⟩

theorem conj (h : M.Definable P) (g : M.Definable Q) :
    M.Definable (fun ρ => P ρ ∧ Q ρ) := by
  obtain ⟨φ, t, v⟩ := h
  obtain ⟨ψ, u, w⟩ := g
  exact ⟨.conj φ ψ, ⟨t, u⟩, fun ρ => and_congr (v ρ) (w ρ)⟩

theorem imp (h : M.Definable P) (g : M.Definable Q) :
    M.Definable (fun ρ => P ρ → Q ρ) :=
  (h.conj g.neg).neg.changePred (by intro ρ; tauto)

theorem iff (h : M.Definable P) (g : M.Definable Q) :
    M.Definable (fun ρ => P ρ ↔ Q ρ) :=
  ((h.imp g).conj (g.imp h)).changePred (fun _ => iff_def.symm)

theorem ex (i : ℕ) (h : M.Definable P) :
    M.Definable (fun ρ => ∃ x, P (Update ρ i x)) := by
  obtain ⟨φ, t, v⟩ := h
  exact ⟨.ex i φ, t, fun ρ => exists_congr (fun x => v (Update ρ i x))⟩

theorem all (i : ℕ) (h : M.Definable P) :
    M.Definable (fun ρ => ∀ x, P (Update ρ i x)) :=
  (ex i h.neg).neg.changePred (fun _ => by simp)

theorem bound (φ : Formula) (b : ℕ) : ∃ k ≥ b, VarsLt (k+2) φ := by
  suffices ∃ m, ∀ k ≥ m, VarsLt (k+2) φ by
    obtain ⟨m,h⟩ := this
    exact ⟨max m b, le_max_right _ _, h _ (le_max_left _ _)⟩
  clear b
  induction φ with
  | eq i j => exact ⟨max i j, fun k hk => by simp only [VarsLt]; omega⟩
  | mem i j => exact ⟨max i j, fun k hk => by simp only [VarsLt]; omega⟩
  | neg p ih => exact ih
  | conj p q ih ig =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := ig
      exact ⟨max m n, fun k hk => ⟨hm k (by omega), hn k (by omega)⟩⟩
  | ex i p ih =>
      obtain ⟨m,hm⟩ := ih
      exact ⟨max m i, fun k hk => ⟨by omega, hm k (by omega)⟩⟩

theorem collect (h : M.Definable P) (p : ℕ → M.A) (i : ℕ) :
    ∃ a, ∀ x, M.N.mem x a ↔ P (Update p i x) := by
  obtain ⟨φ, t, v⟩ := h
  obtain ⟨k, hk, hv⟩ := bound φ i
  obtain ⟨a, ha⟩ := direct_comprehension_from_forward_stratification
    M.N M.neExt level k i (by omega) φ p hv t
  exact ⟨a, fun x => (ha x).trans (v _)⟩
end Definable

end NF
end BoffaF
