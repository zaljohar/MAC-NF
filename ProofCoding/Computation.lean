import ProofCoding.SmallData

/-!
# One cut against an explicitly checked existential computation

At bound p, either use the ordinary falsity query, or supply x ≤ p and
two successful queries at that bound. One is a witness to the claim
"there exists u such that C(x,x,u)". The other is a tableau proof of
the negation of that claim at x. This is a uniform rule with variable x.
It checks both inputs. It does not inspect whether x is the Gödel number
of a particular sentence.

The standard elimination theorem below justifies this new inference
using completeness and numeral transfer. The consistency sentence of
this calculus is kept distinct from the ordinary sentence. In particular
the derivation below does not presuppose that PA proves their equivalence.
-/

namespace ProofCoding.Computation
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction
open BoffaF.Obstruction.PA BoffaF.Obstruction.PA.Macro

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

def call {n : ℕ} (x y p : Build.T Empty n) : Build.F Empty n :=
  Build.compile (Horn.program Program.bRules Program.request) (fun i =>
    if i = 0 then x else if i = 1 then y else if i = 2 then p else z)

theorem call_bounded {n : ℕ} (x y p : Build.T Empty n) :
    BoundedMatrix (call x y p) := Build.bounded _ _

theorem call_standard {n : ℕ} (x y p : Build.T Empty n) (w : Fin n → ℕ) :
    (call x y p).Realize Empty.elim w ↔ Program.source.Realize
      ![Build.val Empty.elim w x,Build.val Empty.elim w y,Build.val Empty.elim w p] := by
  rw [call,Build.compile_iff,Horn.program_iff,Program.source,checker_eval] <;> rfl

theorem call_model (D : BM) {n : ℕ} (x y p : Build.T Empty n) (w : Fin n → NatIn D) :
    (call x y p).Realize Empty.elim w ↔ Program.source.Realize
      ![Internal.val D Empty.elim w x,Internal.val D Empty.elim w y,
        Internal.val D Empty.elim w p] := by
  rw [call,Internal.compile_iff,Internal.program_iff,Program.source,Internal.checker_cert] <;> rfl

def bound : Build.T Empty 1 := .var (.inr 0)

def direct : Predicate :=
  call (Naming.num (Naming.code (⊥ : Predicate))) z bound

def pairTest : Build.F Empty 2 :=
  let x : Build.T Empty 2 := Build.last
  let p := Build.up bound
  call x x p ⊓ call (Naming.num (diagonalName Program.source)) x p

def cut : Predicate := Build.be bound pairTest

def verifier : Predicate := direct ⊔ cut

theorem bounded : BoundedMatrix verifier := by
  have hd : BoundedMatrix direct := call_bounded _ _ _
  have hp : BoundedMatrix pairTest := Build.band (call_bounded _ _ _) (call_bounded _ _ _)
  have hc := Build.bbe bound hp
  exact .imp (Build.bneg hd) hc

theorem direct_standard (p : ℕ) : standard direct p ↔ standard Barrier.ordinary p := by
  unfold standard direct Barrier.ordinary
  rw [call_standard,Build.val_num,refutation_iff,Naming.num_nat] <;> rfl

theorem direct_model (D : BM) (p : NatIn D) :
    predHolds D direct p ↔ predHolds D Barrier.ordinary p := by
  unfold predHolds direct Barrier.ordinary
  rw [call_model,Internal.val_num,refutation_iff,Naming.num_model] <;> rfl

theorem cut_standard (p : ℕ) :
    standard cut p ↔ ∃ x ≤ p, Program.source.Realize ![x,x,p] ∧
      Program.source.Realize ![diagonalName Program.source,x,p] := by
  unfold standard cut
  rw [Build.be_iff]
  apply exists_congr
  intro x
  rw [pairTest,BoundedFormula.realize_inf,call_standard,call_standard,
    Build.val_last,Build.val_up,Build.val_num] <;> rfl

theorem cut_model (D : BM) (p : NatIn D) :
    predHolds D cut p ↔ ∃ x ≤ p, Program.source.Realize ![x,x,p] ∧
      Program.source.Realize ![numeral D (diagonalName Program.source),x,p] := by
  unfold predHolds cut
  rw [Internal.be_iff]
  apply exists_congr
  intro x
  rw [pairTest,BoundedFormula.realize_inf,call_model,call_model,
    Internal.val_last,Internal.val_up,Internal.val_num] <;> rfl

theorem split (D : BM) (p : NatIn D) :
    predHolds D verifier p ↔ predHolds D Barrier.ordinary p ∨ predHolds D cut p := by
  rw [← direct_model]
  exact BoundedFormula.realize_sup

/-- Eliminate the cut at every ordinary input, using actual source
tableaux on the negative side and a model-independent numeral witness
on the positive side. -/
theorem eliminate (p : ℕ) (h : standard cut p) : Ground.Derivation B [] := by
  classical
  obtain ⟨x,_,pos,neg⟩ := (cut_standard p).mp h
  have proof := (Num.source_instances (diagonalPredicate Program.source).not x).mp ⟨p,neg⟩
  by_contra hc
  obtain ⟨D⟩ := MacLane.source_consistency_iff.mp hc
  have no := (Naming.instance_iff D _ _).mp ((proves_iff_models _).mp proof D)
  unfold predHolds at no
  rw [BoundedFormula.realize_not,diagonal_iff] at no
  exact no ⟨numeral D p,(checker_transfer Program.source_bounded D x x p).mpr pos⟩

theorem ordinary_output {p : ℕ} (hp : standard verifier p) :
    ∃ q : ℕ, standard Barrier.ordinary q := by
  have cases' : standard direct p ∨ standard cut p := BoundedFormula.realize_sup.mp hp
  rcases cases' with hd | hc
  · exact ⟨p,(direct_standard p).mp hd⟩
  · exact Barrier.ordinary_refutations.mpr (eliminate p hc)

theorem standard_correct :
    (∃ p : ℕ, standard verifier p) ↔ Ground.Derivation B [] := by
  constructor
  · rintro ⟨p,hp⟩
    exact Barrier.ordinary_refutations.mp (ordinary_output hp)
  · intro h
    obtain ⟨p,hp⟩ := Barrier.ordinary_refutations.mpr h
    refine ⟨p,?_⟩
    unfold standard verifier
    exact BoundedFormula.realize_sup.mpr (.inl ((direct_standard p).mpr hp))

theorem consistency_iff : (ℕ ⊨ con verifier) ↔ Ground.Consistent B := by
  unfold Ground.Consistent
  rw [← standard_correct,not_exists]
  unfold con Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro i
  rw [BoundedFormula.realize_not]
  exact not_congr (iff_of_eq (congrArg₂ (BoundedFormula.Realize _)
    (Subsingleton.elim _ _) (by funext k; fin_cases k; rfl)))

/-- A specific translation on internal certificates. It has no test
of standardness. The size of the encoded goal itself bounds the cut datum. -/
theorem replay (D : BM) (p : NatIn D)
    (h : predHolds D (finishCode Program.source) p) :
    predHolds D verifier p := by
  have hp := (finish_internal Program.source D p).mp h
  let d := diagonalName Program.source
  have small : d ≤ Num.solves d d :=
    (left_lt_join d (join d 0)).le.trans (right_lt_join 31 (join d (join d 0))).le
  have bound := Internal.cert_bound D ((Internal.finish_cert D p).mp h)
  have fits := ((Internal.numeral_le D _ _).mpr small).trans bound
  exact (split D p).mpr (.inr ((cut_model D p).mpr ⟨_,fits,hp,hp⟩))

theorem counter (hc : Ground.Consistent B) :
    ∃ (D : BM) (p : NatIn D), (∀ n, numeral D n < p) ∧
      (∀ c : Chain D, c.J.act p = p) ∧ predHolds D verifier p := by
  obtain ⟨D,p,hp,large,fixed⟩ := Barrier.least_finish hc
  exact ⟨D,p,large,fixed,replay D p hp.1⟩

theorem second (hc : Ground.Consistent B) :
    ¬ ProvesB (conSentence (interpret verifier)) ∧ ¬ PAProves (con verifier) := by
  obtain ⟨D,p,_,_,hp⟩ := counter hc
  have bad : ¬ (NatIn D ⊨ con verifier) := fun h => (con_iff D _).mp h _ hp
  exact ⟨fun h => bad ((con_interpret D _).mp ((proves_iff_models _).mp h D)),
    fun h => bad (transport _ h D)⟩

theorem critical (hc : Ground.Consistent B) (proof : Barrier.Allegation verifier) :
    ∃ (D : BM) (c : Chain D) (m : NatIn D), Critical Barrier.nf verifier D c m := by
  obtain ⟨D,p,_,_,hp⟩ := counter hc
  exact ⟨D,Barrier.necessary D proof (fun h => (con_iff D _).mp h _ hp)⟩

/-- Restricting to any given standard initial interval of NF certificate
bounds gives an actual PA nonprovability assertion with no translation
premise. The interval is part of the sentence. -/
def prefixNF (k : ℕ) : Predicate :=
  (leGuard (Naming.num k)) ⊓ Barrier.nf

theorem all_prefixes (D : BM) (k : ℕ) : NatIn D ⊨ con (prefixNF k) := by
  apply (con_iff D _).mpr
  intro i hi
  unfold predHolds prefixNF at hi
  rw [BoundedFormula.realize_inf] at hi
  obtain ⟨hle,hab⟩ := hi
  let w : Fin 0 → NatIn D := Fin.elim0
  have e : ![i] = Fin.snoc w i := by funext j; fin_cases j; rfl
  rw [e,guard_model,Naming.num_model,Columns.gap] at hle
  obtain ⟨n,_,hn⟩ := Internal.below_numeral D hle
  exact Num.target_nonstandard D hab n hn

theorem prefix_obstruction (hc : Ground.Consistent B) (k : ℕ) :
    ¬ PAProves (reverseSentence (prefixNF k) verifier) ∧
      ¬ PAProves (comparison (prefixNF k) verifier) := by
  obtain ⟨D,p,_,_,hp⟩ := counter hc
  exact both_excluded D (all_prefixes D k) (fun h => (con_iff D _).mp h _ hp)

end ProofCoding.Computation
