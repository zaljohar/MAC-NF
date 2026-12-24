import ProofCoding.Reflect
import ProofCoding.Target
import ProofCoding.Rows
import ArithmeticBarrier

/-!
# The two concrete arithmetic predicates

'ordinary' is the original falsity query. 'extended' also accepts the
special final inference of ArithmeticBarrier.Macro. The names remain
distinct throughout, including in the countermodel theorems.
-/
namespace ProofCoding.Barrier
open FirstOrder Language StrictHomogeneity
open BoffaF.Obstruction BoffaF.Obstruction.PA
open BoffaF.Obstruction.PA.Macro

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

abbrev ordinary : Predicate := refutation Program.source
abbrev extended : Predicate := macroCode Program.source
abbrev nf : Predicate := Program.target

theorem instances (F : Predicate) (n : ℕ) :
    (∃ p : ℕ, Program.source.Realize ![Naming.code F,n,p]) ↔
      ∃ t, Tableau.checkBInstance F n t = true :=
  (Num.source_instances F n).trans (Tableau.acceptBInstance_iff F n).symm

theorem diagonal : DiagonalQuery Program.source :=
  Num.source_instances (diagonalPredicate Program.source).not (diagonalName Program.source)

theorem falsity : OrdinaryQuery Program.source :=
  Num.source_instances (⊥ : Predicate) 0

theorem evidence : DiagonalEvidence Program.source :=
  evidence_of_bounded Program.source_bounded diagonal

theorem ordinary_refutations :
    (∃ p : ℕ, standard ordinary p) ↔ Ground.Derivation B [] :=
  ordinary_of_query falsity

theorem ordinary_trees :
    (∃ p : ℕ, standard ordinary p) ↔ ∃ t, Tableau.checkB t = true :=
  ordinary_refutations.trans Tableau.acceptB_iff.symm

theorem ordinary_standard :
    (ℕ ⊨ con ordinary) ↔ Ground.Consistent B :=
  (bounded_standard_consistency Program.source_bounded diagonal falsity).1

theorem extended_standard :
    (ℕ ⊨ con extended) ↔ Ground.Consistent B :=
  (bounded_standard_consistency Program.source_bounded diagonal falsity).2

theorem standard_meanings :
    ((ℕ ⊨ con nf) ↔ Ground.Consistent WeakBoffa.NFTheory) ∧
    ((ℕ ⊨ con ordinary) ↔ Ground.Consistent B) :=
  ⟨Num.target_consistency_iff, ordinary_standard⟩

theorem standard_comparison (hc : Ground.Consistent B) :
    ℕ ⊨ comparison nf ordinary :=
  (Sentence.realize_iff _).mpr
    ⟨fun _ => ordinary_standard.mpr hc,
     fun hb => Num.target_consistency_iff.mpr
        (MacLane.conNF_of_conBoffaMacLane (ordinary_standard.mp hb))⟩

/-- Standard proof elimination for the extra final inference. -/
theorem standard_expand {p : ℕ} (hp : standard (finishCode Program.source) p) :
    ∃ q : ℕ, standard ordinary q :=
  ordinary_refutations.mpr (eliminate_finish evidence
    ((finish_standard evidence).mp ⟨p,hp⟩))

/-- The same elimination in an arbitrary model, when its original
certificate bound is a numeral. The output bound is a numeral too. -/
theorem numeral_expand (M : BM) (p : ℕ)
    (hp : predHolds M (finishCode Program.source) (numeral M p)) :
    ∃ q : ℕ, predHolds M ordinary (numeral M q) := by
  have hs := (checker_transfer Program.source_bounded M _ _ p).mp
    ((finish_internal Program.source M _).mp hp)
  have hd : standard (finishCode Program.source) p := by
    unfold standard
    rw [finish_iff,Naming.num_nat]
    exact hs
  obtain ⟨q,hq⟩ := standard_expand hd
  refine ⟨q,?_⟩
  unfold standard ordinary at hq
  rw [refutation_iff,Naming.num_nat] at hq
  unfold predHolds ordinary
  rw [refutation_iff,Naming.num_model]
  exact (checker_transfer Program.source_bounded M _ 0 q).mpr hq

theorem expand_iff :
    Expansion Program.source ↔ NonstandardExpansion Program.source := by
  refine ⟨nonstandard_of_expansion,?_⟩
  intro X M p hp
  by_cases h : ∃ n, p = numeral M n
  · obtain ⟨n,rfl⟩ := h
    obtain ⟨q,hq⟩ := numeral_expand M n hp
    exact ⟨_,hq⟩
  · exact X M p (not_exists.mp h) hp

theorem beyond (M : BM) {p : NatIn M} (hp : ∀ n : ℕ, p ≠ numeral M n) (k : ℕ) :
    numeral M k < p := by
  by_contra fail
  obtain ⟨t,ht⟩ := (Columns.gap p (numeral M k)).mpr (le_of_not_gt fail)
  obtain ⟨u,_,eq,_,_⟩ := summands M k p t ht
  exact hp u eq

/-- The second incompleteness conclusion for the extended calculus. -/
theorem extended_second_B (hc : Ground.Consistent B) :
    ¬ ProvesB (conSentence (interpret extended)) :=
  macro_unprovable_B evidence hc

theorem extended_second_PA (hc : Ground.Consistent B) :
    ¬ PAProves (con extended) := by
  intro h
  apply extended_second_B hc
  exact (proves_iff_models _).mpr fun M =>
    (con_interpret M extended).mpr (transport _ h M)

/-- Select the least purported finish certificate. Its bound is fixed
by *every* automorphism even though it exceeds every standard numeral. -/
theorem least_finish (hc : Ground.Consistent B) :
    ∃ (M : BM) (p : NatIn M),
      First (predHolds M (finishCode Program.source)) p ∧
      (∀ n : ℕ, numeral M n < p) ∧
      (∀ c : Chain M, c.J.act p = p) := by
  obtain ⟨M,w,_,hw⟩ := countermodel_nonstandard Program.source_bounded diagonal hc
  obtain ⟨p,hp⟩ := least_proof M _ ⟨w,hw⟩
  refine ⟨M,p,hp,beyond M ?_,fun c =>
    first_fixed c.J (pred_auto M c.j c.auto _) hp⟩
  intro n e
  have h := hp.1
  rw [e] at h
  have hn := (checker_transfer Program.source_bounded M _ _ n).mp
    ((finish_internal Program.source M _).mp h)
  exact hc (eliminate_finish evidence (evidence.enumerate.mp ⟨n,hn⟩))

def Allegation (src : Predicate) : Prop :=
  PAProves (reverseSentence nf src) ∨ PAProves (comparison nf src)

theorem implication {src : Predicate} (M : BM) (proof : Allegation src) :
    NatIn M ⊨ reverseSentence nf src := by
  rcases proof with h | h
  · exact transport _ h M
  · exact (Sentence.realize_imp _).mpr ((Sentence.realize_iff _).mp
      (transport (comparison nf src) h M)).mp

theorem necessary {src : Predicate} (M : BM) (proof : Allegation src)
    (bad : ¬ (NatIn M ⊨ con src)) :
    ∃ (c : Chain M) (m : NatIn M), Critical nf src M c m :=
  critical_in M bad Program.target_bounded
    (fun n hn => Num.target_standard.mp ⟨n,hn⟩) (implication M proof)

/-- A consequence of the *ordinary* PA implication, with no hypothesized
replay, cut, Specker translation, or truth-table decoder. A disjunction
here is weaker than a refutation of the implication. -/
theorem ordinary_alternatives (hc : Ground.Consistent B) (proof : Allegation ordinary) :
    ∃ (M : BM) (p : NatIn M),
      First (predHolds M (finishCode Program.source)) p ∧
      (∀ n : ℕ, numeral M n < p) ∧
      (∀ c : Chain M, c.J.act p = p) ∧
      ((∀ q, ¬ predHolds M ordinary q) ∨
        ∃ (c : Chain M) (m : NatIn M), Critical nf ordinary M c m) := by
  obtain ⟨M,p,hp,large,fixed⟩ := least_finish hc
  refine ⟨M,p,hp,large,fixed,?_⟩
  by_cases h : NatIn M ⊨ con ordinary
  · exact Or.inl ((con_iff M ordinary).mp h)
  · exact Or.inr (necessary M proof h)

theorem extended_critical (hc : Ground.Consistent B) (proof : Allegation extended) :
    ∃ (M : BM) (c : Chain M) (m : NatIn M), Critical nf extended M c m := by
  obtain ⟨M,p,hp,_,_⟩ := least_finish hc
  refine ⟨M,necessary M proof ?_⟩
  intro h
  exact (con_iff M extended).mp h p
    ((split_internal Program.source M p).mpr (.inr hp.1))

end ProofCoding.Barrier
