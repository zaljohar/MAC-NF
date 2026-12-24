import ShiftBarrier.Diagonal
import ExactMac.Collapse

/-!
# A refutation in the original Boffa–Mac Lane calculus

The sentence says each restriction of the shift to a set has an internal
graph on the corresponding rectangle. Its addition to B is inconsistent.
This is independent of the proof predicates used in the PA question.
-/

namespace ShiftBarrier
open FirstOrder Language StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open StrictHomogeneity.ExactFO StrictHomogeneity.ExactFO.Source

/-- Variable order is a, g, x, z. Entries off the rectangle do not matter. -/
def graphSentence : (lang Empty).Sentence :=
  .all (.ex (.all (.all
    (.imp (mem (v 2) (v 0))
      (.imp (mem (v 3) (f (v 0)))
        ((edgeFO (v 2) (v 3) (v 1)).iff (ExactFO.eq (f (v 2)) (v 3))))))))

theorem graph_realize (D : Type) [(lang Empty).Structure D]
    (h : BaseProperties (rel (C := Empty) D)) :
    D ⊨ graphSentence ↔ ∀ a : D, ∃ g : D, ∀ x z : D,
      rel (C := Empty) D x a → rel (C := Empty) D z (shift (C := Empty) D a) →
      (rel (C := Empty) D (ordered h.pair x z) g ↔ shift (C := Empty) D x = z) := by
  rw [ExactFO.sentence_eval]
  simp only [graphSentence,sat_all,sat_ex,sat_imp,sat_iff,sat_mem,
    sat_edgeFO h.pair h.ext,sat_eq,val_v,val_f]
  rfl

theorem edge_bounded {M : Type} {E : M → M → Prop}
    (h : BaseProperties E) (g : M) :
    BDefRel E (fun x z => E (ordered h.pair x z) g) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant g)
    (bdef_ordered h.pair h.ext (.var 0) (.var 1) (.var 2)))
  intro w
  change (∃ t, E t g ∧ ordered h.pair (w 0) (w 1) = t) ↔ _
  constructor
  · rintro ⟨_,ht,rfl⟩
    exact ht
  · exact fun ht => ⟨_,ht,rfl⟩

/-- Extract the source data on the very domain realizing both assertions. -/
theorem no_graph_in_model (D : Type) [(lang Empty).Structure D] [D ⊨ boffa] :
    ¬ (D ⊨ graphSentence) := by
  let E := rel (C := Empty) D
  have hr {φ : (lang Empty).Sentence} (hφ : φ ∈ boffa) : D ⊨ φ :=
    Theory.realize_sentence_of_mem boffa hφ
  have h : BaseProperties E := (eval_base E).mp
    (fun φ hφ => (eval_pure φ).mp (hr (Or.inl ⟨φ,hφ,rfl⟩)))
  let j : D ≃ D := Equiv.ofBijective (shift (C := Empty) D)
    (eval_bijectiveAx.mp (hr (Or.inr (by simp))))
  have hj : Preserves E j :=
    fun x y => (eval_automorphismAx.mp (hr (Or.inr (by simp))) x y).symm
  have hs : ScottShift h.pair (LowerRank E) j :=
    (cardinal_iff D h.pair h.ext j rfl).mp (hr (Or.inr (by simp)))
  obtain ⟨a,ha⟩ := missing_graph h j hj hs
  intro allGraphs
  obtain ⟨g,hg⟩ := (graph_realize D h).mp allGraphs a
  exact ha _ (edge_bounded h g) hg

/-- Closed syntactic obstruction for the graph sentence. -/
theorem graph_refutation :
    Ground.Derivation (boffa ∪ {graphSentence}) [] := by
  letI : Countable (lang Empty).Symbols := source_countable
  by_contra hc
  obtain ⟨D⟩ := Ground.completeness (T := boffa ∪ {graphSentence}) hc
  have hr {φ : (lang Empty).Sentence} (hφ : φ ∈ boffa ∪ {graphSentence}) : D ⊨ φ :=
    Theory.realize_sentence_of_mem (boffa ∪ {graphSentence}) hφ
  haveI : D ⊨ boffa := (Theory.model_iff _).mpr (fun φ h => hr (Or.inl h))
  exact no_graph_in_model D (hr (Or.inr rfl))

/-- On the external reading, Con(B) by itself already implies the
biconditional with NF. The negative question is a question of provability. -/
theorem external_iff_given_B (hc : Ground.Consistent boffa) :
    Ground.Consistent WeakBoffa.NFTheory ↔ Ground.Consistent boffa :=
  ⟨fun _ => hc, conNF_of_conBoffaMacLane⟩

/-- Separation for the anti-diagonal of F cannot be added to the seven
clauses. Only D, injectivity/functionality and Surj enter here. -/
theorem anti_diagonal {M : Type} {E : M → M → Prop} {S : M} {F : M → M → Prop}
    (h : ExactMac.Seven E S F) :
    ¬ ∃ d, ∀ x, E x d ↔ E x S ∧ ¬ ∃ y, F x y ∧ E x y := by
  rintro ⟨d,hd⟩
  have sub : ExactMac.FSubset E d S := fun x hx => ((hd x).mp hx).1
  obtain ⟨a,ha⟩ := h.Surj d sub
  have dom := (h.D a).mp ⟨d,ha⟩
  have out : ¬ E a d := fun mem => ((hd a).mp mem).2 ⟨d,ha,mem⟩
  apply out
  apply (hd a).mpr
  refine ⟨dom,?_⟩
  rintro ⟨y,hy,hay⟩
  have e : y = d := (h.I a y a d hy ha).mp rfl
  exact out (e ▸ hay)

/-- A concrete model of all the pure axioms admits neither expansion on
its unchanged domain. In particular a construction for Mac_F must be free
to change the ambient model. This is compatible with equiconsistency. -/
theorem neither_expansion :
    ∃ (M : Type) (E : M → M → Prop) (_ : Nonempty M) (h : BaseProperties E),
      (¬ HasShift h) ∧ (∀ (S : M) (F : M → M → Prop), ¬ ExactMac.Seven E S F) := by
  refine ⟨ExactMac.Cumulative.Carrier, ExactMac.Cumulative.E,
    ⟨ExactMac.Cumulative.zeroLevel⟩, ExactMac.Cumulative.properties,
    no_well_founded_shift _ ExactMac.Cumulative.membership_wf, ?_⟩
  intro S F hf
  exact anti_diagonal hf (ExactMac.Cumulative.restrict S
    (fun x => ¬ ∃ y, F x y ∧ ExactMac.Cumulative.E x y))

end ShiftBarrier
