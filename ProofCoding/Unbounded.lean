import ProofCoding.Maximum
import ProofCoding.Visibility
import ProofCoding.Computation

/-!
# A nonstandard data value must occur

The number supplied to the checker is a bound. Its being nonstandard
would not by itself prevent an ordinary proof with a very large bound.
Here the nonstandard value is a fact actually read from a line, and
is the maximum of the entire internal list of facts.
-/
namespace ProofCoding.Internal
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction

set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

variable (D : BM)

def LargeLine (a b n : NatIn D) : Prop :=
  ∃ i ≤ n, ∃ z, beta D a b i z ∧ (∀ k : ℕ, PA.numeral D k < z) ∧
    ∀ j ≤ n, ∀ y, beta D a b j y → y ≤ z

def LargeRun (rules : List Rule) (goal p : NatIn D) : Prop :=
  ∃ a ≤ p, ∃ b ≤ p, ∃ n ≤ p, beta D a b n goal ∧
    (∀ i ≤ n, Step D rules p a b i) ∧ LargeLine D a b n

theorem LargeRun.certificate {rules : List Rule} {goal p : NatIn D}
    (h : LargeRun D rules goal p) : Certificate D rules goal p := by
  obtain ⟨a,ha,b,hb,n,hn,last,steps,_⟩ := h
  exact ⟨a,ha,b,hb,n,hn,last,steps⟩

theorem large_line {rules : List Rule} {goal p a b n : NatIn D}
    (last : beta D a b n goal) (steps : ∀ i ≤ n, Step D rules p a b i)
    (recap : ∀ t : NatIn D, (∃ a b n, beta D a b n goal ∧
      ∀ i ≤ n, Step D rules p a b i ∧ ∃ y ≤ t, beta D a b i y) →
        Capped D rules goal t)
    (small : ∀ k : ℕ, ¬ Capped D rules goal (PA.numeral D k)) :
    LargeLine D a b n := by
  obtain ⟨i,hi,z,hz,maximum⟩ := beta_max D a b n
  refine ⟨i,hi,z,hz,Barrier.beyond D ?_,maximum⟩
  intro k eq
  apply small k
  rw [← eq]
  apply recap z
  refine ⟨a,b,n,last,?_⟩
  intro j hj
  obtain ⟨y,hy⟩ := beta_exists D a b j
  exact ⟨steps j hj,y,maximum j hj y hy,hy⟩

theorem nf_line {p a b n : NatIn D}
    (last : beta D a b n (PA.numeral D Program.nfGoal))
    (steps : ∀ i ≤ n, Step D Program.nfRules p a b i) :
    LargeLine D a b n :=
  large_line D last steps (fun _ h => nf_recapped D h) (small_nf D)

theorem nf_large {p : NatIn D} (h : PA.predHolds D Barrier.nf p) :
    LargeRun D Program.nfRules (PA.numeral D Program.nfGoal) p := by
  obtain ⟨a,ha,b,hb,n,hn,last,steps⟩ := (nf_cert D p).mp h
  exact ⟨a,ha,b,hb,n,hn,last,steps,nf_line D last steps⟩

theorem finish_line (hc : Ground.Consistent B) {p a b n : NatIn D}
    (last : beta D a b n (DiagGoal D))
    (steps : ∀ i ≤ n, Step D Program.bRules p a b i) :
    LargeLine D a b n :=
  large_line D last steps (fun _ h => b_recapped D h)
    (fun k h => hc (Barrier.ordinary_refutations.mp (expand_small D k h)))

theorem finish_large (hc : Ground.Consistent B) {p : NatIn D}
    (h : PA.predHolds D (PA.Macro.finishCode Program.source) p) :
    LargeRun D Program.bRules (DiagGoal D) p := by
  obtain ⟨a,ha,b,hb,n,hn,last,steps⟩ := (finish_cert D p).mp h
  exact ⟨a,ha,b,hb,n,hn,last,steps,finish_line D hc last steps⟩

end ProofCoding.Internal

namespace ProofCoding.Barrier
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction
open BoffaF.Obstruction.PA BoffaF.Obstruction.PA.Macro

/-- The concrete alternative for the original comparison. Every row in
the first certificate and in the possible NF certificate obeys the
finite program for that theory. The second certificate is required only
if ordinary internal consistency fails in the chosen reduct. -/
theorem large_alternatives (hc : Ground.Consistent B) (h : Allegation ordinary) :
    ∃ (D : BM) (p : NatIn D),
      First (predHolds D (finishCode Program.source)) p ∧
      (∀ c : Chain D, c.J.act p = p) ∧
      Internal.LargeRun D Program.bRules (Internal.DiagGoal D) p ∧
      ((NatIn D ⊨ con ordinary) ∨
        ∃ (c : Chain D) (m : NatIn D), Critical nf ordinary D c m ∧
          Internal.LargeRun D Program.nfRules (numeral D Program.nfGoal) m) := by
  obtain ⟨D,p,least,_,fixed,alt⟩ := ordinary_alternatives hc h
  refine ⟨D,p,least,fixed,Internal.finish_large D hc least.1,?_⟩
  rcases alt with safe | ⟨c,m,crit⟩
  · exact .inl ((con_iff D _).mpr safe)
  · exact .inr ⟨c,m,crit,Internal.nf_large D crit.least.1⟩

end ProofCoding.Barrier
