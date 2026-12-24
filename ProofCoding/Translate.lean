import ProofCoding.Computation

/-!
# Numerical checking and standard proof translation

Run the bounded program on ordinary registers. A certificate number
bounds the two beta parameters, the last index and the rule assignments.
The outputs below are such numbers, not kernel proof objects.

For the conversions by search, existence is proved before defining a
total function. The search checks candidates starting at zero. The
existence argument is only used for termination. This supplies neither
a primitive recursive time bound nor a proof of totality in PA.
-/
namespace ProofCoding

def Code.run (v : ℕ → ℕ) : Code → Bool
  | .bot => false
  | .eq x y => decide (Expr.eval v x = Expr.eval v y)
  | .lt x y => decide (Expr.eval v x < Expr.eval v y)
  | .row a b i r =>
    decide (beta (Expr.eval v a) (Expr.eval v b) (Expr.eval v i) = Expr.eval v r)
  | .imp φ ψ => if Code.run v φ then Code.run v ψ else true
  | .all i t φ => (List.range (Expr.eval v t + 1)).all
      (fun x => Code.run (Function.update v i x) φ)

theorem Code.run_iff (v : ℕ → ℕ) (c : Code) :
    c.run v = true ↔ Code.eval v c := by
  induction c generalizing v with
  | bot => simp [Code.run,Code.eval]
  | eq => simp [Code.run,Code.eval]
  | lt => simp [Code.run,Code.eval]
  | row => simp [Code.run,Code.eval]
  | imp φ ψ ih ik =>
    rw [Code.run,Code.eval,← ih v,← ik v]
    by_cases h : Code.run v φ = true <;> simp [h]
  | all i t φ ih =>
    simp only [Code.run,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,ih,Code.eval]

namespace Translate
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction
open BoffaF.Obstruction.PA
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

def run (rs : List ProofCoding.Rule) (e : Expr) (x y p : ℕ) : Bool :=
  Code.run (fun | 0 => x | 1 => y | 2 => p | _ => 0) (Horn.program rs e)

theorem run_iff (rs : List ProofCoding.Rule) (e : Expr) (x y p : ℕ) :
    run rs e x y p = true ↔ Certificate rs (Expr.eval (inputs x y) e) p := by
  rw [run,Code.run_iff,Horn.program_iff] <;> rfl

def query := run Program.bRules Program.request
def ordinary (p : ℕ) := query (Naming.code (⊥ : Predicate)) 0 p
def finish (p : ℕ) := query (diagonalName Program.source) (diagonalName Program.source) p
def target (p : ℕ) := run Program.nfRules (.lit Program.nfGoal) 0 0 p

theorem query_iff (x n p : ℕ) :
    query x n p = true ↔ Program.source.Realize ![x,n,p] :=
  (run_iff _ _ x n p).trans (checker_eval _ _ x n p).symm

theorem ordinary_iff (p : ℕ) :
    ordinary p = true ↔ standard Barrier.ordinary p := by
  unfold ordinary standard Barrier.ordinary
  rw [refutation_iff,Naming.num_nat]
  exact query_iff _ 0 p

theorem finish_iff (p : ℕ) :
    finish p = true ↔ standard (Macro.finishCode Program.source) p := by
  unfold finish standard
  rw [Macro.finish_iff,Naming.num_nat]
  exact query_iff _ _ _

theorem target_iff (p : ℕ) : target p = true ↔ standard Barrier.nf p :=
  (run_iff Program.nfRules (.lit Program.nfGoal) 0 0 p).trans
    (check_iff Program.nfRules Program.nfGoal p).symm

def computation (p : ℕ) : Bool :=
  ordinary p || (List.range (p+1)).any fun x =>
    query x x p && query (diagonalName Program.source) x p

theorem computation_iff (p : ℕ) :
    computation p = true ↔ standard Computation.verifier p := by
  have split : standard Computation.verifier p ↔
      standard Computation.direct p ∨ standard Computation.cut p :=
    BoundedFormula.realize_sup
  rw [split,Computation.direct_standard,Computation.cut_standard]
  simp only [computation,Bool.or_eq_true,ordinary_iff,List.any_eq_true,List.mem_range,
    Nat.lt_succ_iff,Bool.and_eq_true,query_iff]

/-- Searching unboundedly is justified by the separate existence proof.
All recursive calls increase the counter, without computing the measure
at runtime. -/
def seek (f : ℕ → Bool) (hit : ∃ q, f q = true) (i : ℕ) (hi : i ≤ Nat.find hit) :
    {q : ℕ // f q = true} :=
  if ok : f i = true then ⟨i,ok⟩
  else
    have ne : i ≠ Nat.find hit := fun h => ok (h.symm ▸ Nat.find_spec hit)
    have lt : i < Nat.find hit := lt_of_le_of_ne hi ne
    seek f hit (i+1) lt
termination_by Nat.find hit - i
decreasing_by omega

def convert (fromCheck toCheck : ℕ → Bool)
    (total : ∀ p, fromCheck p = true → ∃ q, toCheck q = true)
    (p : ℕ) : Option ℕ :=
  if h : fromCheck p = true then some (seek toCheck (total p h) 0 (Nat.zero_le _)).val
  else none

theorem convert_iff (f g : ℕ → Bool) (ht : ∀ p, f p = true → ∃ q, g q = true)
    (p : ℕ) : (∃ q, convert f g ht p = some q ∧ g q = true) ↔ f p = true := by
  unfold convert
  by_cases h : f p = true
  · rw [dif_pos h]
    exact ⟨fun _ => h,fun _ => ⟨_,rfl,(seek g (ht p h) 0 (Nat.zero_le _)).property⟩⟩
  · simp [h]

theorem canExpand (p : ℕ) (h : finish p = true) : ∃ q, ordinary q = true := by
  obtain ⟨q,hq⟩ := Barrier.standard_expand ((finish_iff p).mp h)
  exact ⟨q,(ordinary_iff q).mpr hq⟩

theorem canEliminate (p : ℕ) (h : computation p = true) : ∃ q, ordinary q = true := by
  obtain ⟨q,hq⟩ := Computation.ordinary_output ((computation_iff p).mp h)
  exact ⟨q,(ordinary_iff q).mpr hq⟩

def expand := convert finish ordinary canExpand
def eliminate := convert computation ordinary canEliminate

theorem expand_spec (p : ℕ) :
    (∃ q, expand p = some q ∧ ordinary q = true) ↔ finish p = true :=
  convert_iff _ _ canExpand p

theorem eliminate_spec (p : ℕ) :
    (∃ q, eliminate p = some q ∧ ordinary q = true) ↔ computation p = true :=
  convert_iff _ _ canEliminate p

/-- Conversions from proof trees into bounds accepted by the arithmetic
checker. They use exactly the same search over the output checker. -/
def sourceTree (t : Tableau.BProof) (h : Tableau.checkB t = true) :
    {p : ℕ // ordinary p = true} :=
  seek ordinary (by
    obtain ⟨p,hp⟩ := Barrier.ordinary_trees.mpr ⟨t,h⟩
    exact ⟨p,(ordinary_iff p).mpr hp⟩) 0 (Nat.zero_le _)

def nfTree (t : Tableau.NFProof) (h : Tableau.checkNF t = true) :
    {p : ℕ // target p = true} :=
  seek target (by
    obtain ⟨p,hp⟩ := Num.target_tableau.mpr ⟨t,h⟩
    exact ⟨p,(target_iff p).mpr hp⟩) 0 (Nat.zero_le _)

def namedTree (F : Predicate) (n : ℕ) (t : Tableau.InstanceProof)
    (h : Tableau.checkBInstance F n t = true) :
    {p : ℕ // query (Naming.code F) n p = true} :=
  seek (query (Naming.code F) n) (by
    obtain ⟨p,hp⟩ := (Barrier.instances F n).mpr ⟨t,h⟩
    exact ⟨p,(query_iff _ _ _).mpr hp⟩) 0 (Nat.zero_le _)

end Translate
end ProofCoding
