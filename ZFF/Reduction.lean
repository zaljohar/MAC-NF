import ZFF.RayMatch
import ZFF.Tails
import ZFF.Bridge

/-!
The combinatorial calculation ends at graph_agreement. The model-theoretic
argument starts at finite_of_copy. Between them the pure-set transfer is
displayed as an explicit hypothesis on **finite** incidence observations.
-/
namespace ZFF
open Ray EF
universe u

/-- A separate graph carrier may be chosen at each finite depth. -/
theorem graph_agreement (n : Nat) :
    ∃ a b c d : Nat, a < b ∧ b < c ∧ c < d ∧
    color n (frame a (highCut b c d)) = color n (nextFrame a (highCut b c d)) := by
  obtain ⟨a,b,c,d,ab,bc,cd,eq⟩ := adjacentTriples (finiteColor n)
    (fun i j k => color n (frame i (low j k)))
  obtain ⟨L⟩ := tail_transport a b c d bc cd
  obtain ⟨R⟩ := powerTransport a b (highCut b c d) ab (cut_zero b c d)
  have rr : color n (nextFrame a (highCut b c d)) =
      color n (frame b (fun i => highCut b c d i - 1)) := R.colorEq n
  rw [cut_next bc] at rr
  exact ⟨a,b,c,d,ab,bc,cd,(L.colorEq n).symm.trans (eq.trans rr.symm)⟩

/-- Realization of two specified finite observations in pure set theory.
No expansion of the language of Separation or Replacement. -/
def Realized (n : Nat) (D E : Frame.{0,0}) : Prop :=
  ∃ (M : Type u) (B : Base M) (S P : M), ZF B ∧
    (∀ y, B.mem y P ↔ Sub B y S) ∧
    color n D = color n (arena B S) ∧ color n E = color n (arena B P)

/-- A finite-rank transfer problem for a single graph carrier and
its supported power. Neither a finite-game agreement nor F is assumed here. -/
def PureTransfer : Prop :=
  ∀ (a b c d : Nat), a < b → b < c → c < d → ∀ n,
    Realized.{u} n (frame a (highCut b c d)) (nextFrame a (highCut b c d))

theorem finite_of_copy (h : PureTransfer.{u}) : FiniteComparisons.{u} := by
  intro n
  obtain ⟨a,b,c,d,ab,bc,cd,e⟩ := graph_agreement n
  obtain ⟨M,B,S,P,z,p,l,r⟩ := h a b c d ab bc cd n
  exact ⟨⟨M,B,S,P,z,p,EF.wins (l.symm.trans (e.trans r))⟩⟩

theorem model_of_transfer (h : PureTransfer.{u}) : HasModel.{u} :=
  model_of_finite (finite_of_copy h)

theorem con_of_transfer (h : PureTransfer.{u}) : Con :=
  con_of_model (model_of_transfer h)

end ZFF
