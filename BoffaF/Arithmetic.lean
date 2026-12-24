import BoffaF.Obstruction

/-!
# Arithmetic specialization of the obstruction

Here numbers are objects of the given model belonging to every inductive
set. The three proof predicates are explicit parameters. A Lean derivation
in the external tableau calculus and an element of a model's omega are
different kinds of objects.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.CoherentTagged
open FirstOrder Language

/-- x belongs to every set containing zero and closed under successor. -/
def numberFormula : Fml Empty 1 :=
  .all (.imp ((ExactZF.emptyIn.conj ExactZF.closedSucc).rename (fun _ => (1 : Fin 2)))
    (.mem (.var 0) (.var 1)))

def InductiveSet (D : BM) (a : D) : Prop :=
  (∃ e, (∀ x, ¬ MemB D x e) ∧ MemB D e a) ∧
  (∀ x, MemB D x a → ∃ y, MemB D y a ∧ Successor (MemB D) x y)

theorem inductive_meaning (D : BM) (a : D) :
    (ExactZF.emptyIn.conj ExactZF.closedSucc).eval (MemB D) Empty.elim
      (fun _ => a) ↔ InductiveSet D a := by
  classical
  simp [ExactZF.emptyIn, ExactZF.closedSucc, ExactZF.successor3,
    InductiveSet, Successor, Fml.eval, Atom.eval, Fin.snoc]
  intro _ _ _
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  tauto

theorem number_meaning (D : BM) (x : D) :
    holdsAt D numberFormula x ↔ ∀ a : D, InductiveSet D a → MemB D x a := by
  unfold holdsAt numberFormula
  simp only [Fml.eval, Fml.eval_rename]
  apply forall_congr'
  intro a
  exact imp_congr (inductive_meaning D a) Iff.rfl

abbrev NatIn (D : BM) := {x : D // holdsAt D numberFormula x}

def conSentence (refutes : Fml Empty 1) : BLang.Sentence :=
  consistencySentence numberFormula refutes

theorem con_meaning (D : BM) (p : Fml Empty 1) :
    D ⊨ conSentence p ↔ ∀ x : NatIn D, ¬ holdsAt D p x.val := by
  rw [conSentence, consistencySentence, ExactFO.eval_pure]
  change (∀ x : D, holdsAt D numberFormula x → ¬ holdsAt D p x) ↔ _
  exact ⟨fun h x => h x.val x.property, fun h x hx => h ⟨x,hx⟩⟩

/-- The arithmetic obligations for the specified pair of proof predicates.
The index order must enumerate all internal natural numbers. All retained
paths must be computed on the bounded cardinal graph from the model. -/
inductive ArithmeticAt (D : BM) (h : BaseProperties (MemB D)) (j : D ≃ D)
    (a r : D) (nf tt : Fml Empty 1) : Prop where
  | intro {I : Type} [LinearOrder I] (T : Clock I) (J : ClockShift T)
      (e : I ≃ NatIn D)
      (order : ∀ i k, i < k ↔ MemB D (e i).val (e k).val)
      (zero : ∀ z, ¬ MemB D z (e T.zero).val)
      (successor : ∀ i, Successor (MemB D) (e i).val (e (T.next i)).val)
      (action : ∀ i, (e (J.act i)).val = j (e i).val)
      (P : Paths J (fun X : Set D => j '' X) (powerEdge h r))
      (tables : ∀ start : powerEdge h r (cardAt h r a) (j '' (cardAt h r a)),
        ∃ A : Tables (P.orbit (cardAt h r a) start),
          (∀ i, A.refutesNF i ↔ holdsAt D nf (e i).val) ∧
          (∀ i, A.refutesTT i ↔ holdsAt D tt (e i).val)) :
      ArithmeticAt D h j a r nf tt

/-- No standardness or set-coded restriction of j is assumed. -/
def ArithmeticCoding (nf tt : Fml Empty 1) : Prop :=
  ∀ (D : BM) (h : BaseProperties (MemB D)) (j : D ≃ D),
    (⇑j) = ExactFO.shift (C := Empty) D →
    (∀ x y, MemB D (j x) (j y) ↔ MemB D x y) →
    ∀ a r : D, RankOf (MemB D) a r → j r = r → (∃ x, MemB D x a) →
      ArithmeticAt D h j a r nf tt

theorem toBoundedCoding {nf tt : Fml Empty 1} (H : ArithmeticCoding nf tt) :
    BoundedCoding (conSentence nf) := by
  intro D h j hj0 hj a r ha hr hn
  cases H D h j hj0 hj a r ha hr hn with
  | intro T J e _ _ _ action P tables =>
      exact HasCoding.of_formulas P D j hj numberFormula nf tt e action tables

/-- Conditional internal provability, with the actual number formula fixed. -/
theorem proves_consistency {nf tt : Fml Empty 1} (H : ArithmeticCoding nf tt) :
    ProvesB (conSentence nf) :=
  internal_consistency _ (toBoundedCoding H)

/-- The two consistency sentences are interpreted in the same model. -/
theorem countermodel_to_reverse {nf tt source : Fml Empty 1}
    (H : ArithmeticCoding nf tt) (G : DiagonalData (conSentence source))
    (hc : Ground.Consistent B) :
    ∃ D : BM, (D ⊨ conSentence nf) ∧ ¬ (D ⊨ conSentence source) := by
  classical
  by_contra no
  apply second_incompleteness G hc
  apply (proves_iff_models _).mpr
  intro D
  by_contra hn
  exact no ⟨D,(proves_iff_models _).mp (proves_consistency H) D,hn⟩

/-- The metatheory of the reverse reduction is supplied explicitly.
For the PA instance one must supply its interpretation and proof transport. -/
theorem obstruction {nf tt source : Fml Empty 1}
    (H : ArithmeticCoding nf tt) (G : DiagonalData (conSentence source))
    (hc : Ground.Consistent B)
    {L : Language.{0,0}} (PA : L.Theory)
    (interpret : L.Sentence → BLang.Sentence)
    (transport : ∀ φ : L.Sentence, Ground.Derivation (PA ∪ {φ.not}) [] →
      ProvesB (interpret φ))
    (rev : L.Sentence)
    (meaning : interpret rev = (conSentence nf).imp (conSentence source)) :
    ¬ Ground.Derivation (PA ∪ {rev.not}) [] :=
  no_reverse_in_PA (toBoundedCoding H) G hc PA interpret transport rev meaning

end BoffaF.Obstruction
