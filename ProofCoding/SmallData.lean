import ProofCoding.Source
import ProofCoding.InternalHorn
import ProofCoding.Order

/-!
# Reflection with arbitrarily long internally finite runs

The bound here applies to facts and to the variables of the rule firing
at each line. It does not bound the two beta parameters or the length.
A run confined to a standard initial segment cannot create a new theorem
even by using nonstandardly many lines. To see this we represent the
restriction of external derivability to that segment by a set of the
model and use a least counterexample inside the model.
-/

namespace ProofCoding.Internal
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction

set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable (D : BM)

theorem below_numeral {x : NatIn D} {n : ℕ} (h : x ≤ PA.numeral D n) :
    ∃ k ≤ n, x = PA.numeral D k := by
  obtain ⟨y,hy⟩ := (PA.Columns.gap x (PA.numeral D n)).mpr h
  obtain ⟨u,v,hu,_,e⟩ := PA.Macro.summands D n x y hy
  exact ⟨u,by omega,hu⟩

private theorem finite_formula (P : NatIn D → Prop) (n : ℕ) :
    ∃ φ : PA.Predicate, ∀ i ≤ n, PA.predHolds D φ (PA.numeral D i) ↔ P (PA.numeral D i) := by
  classical
  have test (k : ℕ) : ∃ φ : PA.Predicate, ∀ i : ℕ,
      PA.predHolds D φ (PA.numeral D i) ↔ (i = k ∧ P (PA.numeral D k)) := by
    by_cases yes : P (PA.numeral D k)
    · refine ⟨(.var (.inr 0) : Build.T Empty 1).bdEqual (PA.Naming.num k),?_⟩
      intro i
      unfold PA.predHolds
      rw [BoundedFormula.realize_bdEqual,PA.Naming.num_model]
      change (PA.numeral D i = PA.numeral D k) ↔ _
      exact (PA.numeral_injective D).eq_iff.trans (and_iff_left yes).symm
    · refine ⟨⊥,fun i => ?_⟩
      exact ⟨fun h => False.elim h,fun h => (yes h.2).elim⟩
  induction n with
  | zero =>
    obtain ⟨φ,hφ⟩ := test 0
    refine ⟨φ,?_⟩
    intro i hi
    have e : i = 0 := by omega
    subst i
    exact (hφ 0).trans (and_iff_right rfl)
  | succ n ih =>
    obtain ⟨φ,hφ⟩ := ih
    obtain ⟨ψ,hψ⟩ := test (n+1)
    let gate : PA.Predicate := (.var (.inr 0) : Build.T Empty 1).bdEqual (PA.Naming.num (n+1))
    refine ⟨(gate.not ⊓ φ) ⊔ ψ,?_⟩
    intro i hi
    have hg : PA.predHolds D gate (PA.numeral D i) ↔ i = n+1 := by
      unfold PA.predHolds gate
      rw [BoundedFormula.realize_bdEqual,PA.Naming.num_model]
      exact (PA.numeral_injective D).eq_iff
    have eq : PA.predHolds D ((gate.not ⊓ φ) ⊔ ψ) (PA.numeral D i) ↔
        (¬ PA.predHolds D gate (PA.numeral D i) ∧ PA.predHolds D φ (PA.numeral D i)) ∨
        PA.predHolds D ψ (PA.numeral D i) := by
      unfold PA.predHolds
      rw [BoundedFormula.realize_sup,BoundedFormula.realize_inf,BoundedFormula.realize_not]
    rw [eq,hg,hψ]
    by_cases e : i = n+1
    · subst i
      simp
    · simp [e,hφ i (by omega)]

/-- Every external predicate restricted to a standard segment is stored. -/
theorem stored_below (P : NatIn D → Prop) (n : ℕ) :
    ∃ S : D, ∀ i : NatIn D, i ≤ PA.numeral D n → (MemB D i.val S ↔ P i) := by
  obtain ⟨φ,eq⟩ := finite_formula D P n
  obtain ⟨S,hs⟩ := PA.unary_exists (D := D) Empty.elim φ
  refine ⟨S,?_⟩
  intro i hi
  obtain ⟨k,hk,rfl⟩ := below_numeral D hi
  exact (hs _).trans (eq k hk)

def StandardFact (rules : List Rule) (x : NatIn D) : Prop :=
  ∃ y : ℕ, x = PA.numeral D y ∧ Derives rules y

theorem standard_at (rules : List Rule) (x : ℕ) :
    StandardFact D rules (PA.numeral D x) ↔ Derives rules x := by
  constructor
  · rintro ⟨y,eq,h⟩
    exact (PA.numeral_injective D eq).symm ▸ h
  · exact fun h => ⟨x,rfl,h⟩

theorem reflect_capped {rules : List Rule} {n : ℕ} {goal : NatIn D}
    (h : Capped D rules goal (PA.numeral D n)) : StandardFact D rules goal := by
  classical
  refine cert_sound_capped D h _ (stored_below D (StandardFact D rules) n) ?_
  intro r hr w hw tests _ body
  have pick (i : ℕ) : ∃ k : ℕ, i ∈ r.vars → w i = PA.numeral D k := by
    by_cases hi : i ∈ r.vars
    · obtain ⟨k,_,eq⟩ := below_numeral D (hw i hi)
      exact ⟨k,fun _ => eq⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose v hv using pick
  have transport (e : Expr) (sub : ∀ k ∈ e.vars, k ∈ r.vars) :
      expr D w e = PA.numeral D (Expr.eval v e) :=
    (expr_congr D e (w := PA.numeral D ∘ v) (fun i hi => hv i (sub i hi))).trans
      (expr_numeral D v e)
  rw [transport r.head (fun _ h => List.mem_append.mpr (.inl h)),standard_at]
  apply Derives.step r hr v
  · intro t ht
    have m (i : ℕ) (hi : i ∈ t.1.vars ++ t.2.vars) : i ∈ r.vars :=
      List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨t,ht,hi⟩))))
    have hlt := tests t ht
    rw [transport t.1 (fun i h => m i (List.mem_append.mpr (.inl h))),
      transport t.2 (fun i h => m i (List.mem_append.mpr (.inr h))),numeral_lt] at hlt
    exact hlt
  · intro e he
    have hb := (body e he).2
    have sub (i : ℕ) (hi : i ∈ e.vars) : i ∈ r.vars :=
      List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inl (List.mem_flatMap.mpr ⟨e,he,hi⟩))))
    rw [transport e sub,standard_at] at hb
    exact hb

theorem extract {rules : List Rule} {n goal : ℕ}
    (h : Capped D rules (PA.numeral D goal) (PA.numeral D n)) :
    Derives rules goal :=
  (standard_at D rules goal).mp (reflect_capped D h)

theorem small_nf (n : ℕ) :
    ¬ Capped D Program.nfRules (PA.numeral D Program.nfGoal) (PA.numeral D n) :=
  fun h => Num.target_consistent (Program.target_meaning.mpr (extract D h))

theorem small_query (F : PA.Predicate) (x n : ℕ)
    (h : Capped D Program.bRules
      (PA.numeral D (Num.solves (PA.Naming.code F) x)) (PA.numeral D n)) :
    ProvesB (PA.Naming.instanceOf F x) :=
  Num.reflect_instance F x (extract D h)

/-- The standard cap is sufficient for the original output query even
when the two beta parameters and the line count have no standard bound. -/
theorem expand_small (n : ℕ)
    (h : Capped D Program.bRules (PA.numeral D (Num.solves
      (PA.diagonalName Program.source) (PA.diagonalName Program.source))) (PA.numeral D n)) :
    ∃ q : ℕ, PA.standard Barrier.ordinary q :=
  Barrier.ordinary_refutations.mpr
    (PA.Macro.eliminate_finish Barrier.evidence
      (small_query D (PA.diagonalPredicate Program.source).not _ n h))

theorem finish_goal (x y : ℕ) :
    expr D (args D (PA.numeral D x) (PA.numeral D y)) Program.request =
      PA.numeral D (Num.solves x y) := by
  have eq : args D (PA.numeral D x) (PA.numeral D y) =
      PA.numeral D ∘ inputs x y := by
    funext j
    match j with
    | 0 => rfl
    | 1 => rfl
    | k+2 => rfl
  rw [eq,expr_numeral] <;> rfl

noncomputable def DiagGoal (M : BM) : NatIn M := PA.numeral M (Num.solves
  (PA.diagonalName Program.source) (PA.diagonalName Program.source))

theorem finish_cert (p : NatIn D) :
    PA.predHolds D (PA.Macro.finishCode Program.source) p ↔
      Certificate D Program.bRules (DiagGoal D) p := by
  rw [PA.Macro.finish_internal,Program.source,checker_cert,finish_goal] <;> rfl

theorem ordinary_cert (p : NatIn D) :
    PA.predHolds D Barrier.ordinary p ↔
      Certificate D Program.bRules
        (PA.numeral D (Num.solves (PA.Naming.code (⊥ : PA.Predicate)) 0)) p := by
  unfold PA.predHolds Barrier.ordinary
  rw [PA.refutation_iff,PA.Naming.num_model]
  change Program.source.Realize ![PA.numeral D (PA.Naming.code (⊥ : PA.Predicate)),
    PA.numeral D 0,p] ↔ _
  rw [Program.source,checker_cert,finish_goal]

theorem nf_cert (p : NatIn D) :
    PA.predHolds D Barrier.nf p ↔
      Certificate D Program.nfRules (PA.numeral D Program.nfGoal) p :=
  check_cert D _ _ _

end ProofCoding.Internal
