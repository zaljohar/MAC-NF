import BoffaF.Segments
import BoffaF.Atoms
import BoffaF.TruthTransport

/-!
# Ruling out decoded ambiguity refutations

There are two different orders of quantification here. The decoder must
give one bounded test for the sentence list before any vertex is chosen.
Assignments, atom tables, and satisfaction tables may be built afterwards
in the particular tower chosen at a pair of matching vertices.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.DefinableMaps
open StrictHomogeneity.BoundedBoffa StrictHomogeneity.MacLane
open NatIn

variable {D : BM}

/-- A bounded test may use any fixed set parameters, including a least
proof code. A test can also have the form "the ordered pair belongs to G"
for an internally stored table G. -/
structure Test (c : Chain D) where
  formula : Fml D 2
  bounded : Delta0 formula
  fixed : formula.mapConsts c.j = formula

namespace Test
variable {c : Chain D} (q : Test c)

def bit (x k : D) := q.formula.eval (MemB D) id ![x,k]

theorem definable : BDefRel (MemB D) q.bit := by
  refine ⟨q.formula,q.bounded,?_⟩
  intro v
  have ev : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  exact iff_of_eq (congrArg (q.formula.eval (MemB D) id) ev)

theorem transport (x k : D) : q.bit (c.j x) (c.j k) ↔ q.bit x k := by
  have eq : c.j ∘ ![x,k] = ![c.j x,c.j k] := by funext i; fin_cases i <;> rfl
  have e := Fml.eval_mapConsts (MemB D) id (⇑c.j) q.formula (c.j ∘ ![x,k])
  rw [q.fixed,Function.id_comp] at e
  have h := e.trans (eval_auto c.j c.auto q.formula ![x,k])
  rw [eq] at h
  exact h

def atLevel (i z : NatIn D) : Prop := q.bit (c.v i) z.val

theorem pair (n : NatIn D) :
    ∃ i : NatIn D, ∀ z : NatIn D, z < n →
      (q.atLevel i z ↔ q.atLevel ((clock D).next i) z) :=
  c.adjacent q.bit q.definable q.transport n

end Test

namespace Chain

variable {c : Chain D} {i k : NatIn D}

theorem segment_iso (T S : c.Segment i k) :
    ∃ W G : D, ∀ j : NatIn D, j ≤ k → T.Row S W G j.val :=
  towerIso T S ⟨_,c.tail_step i _⟩

/-- Semantic forms of Hilbert axioms and the two typed set axioms.
The formula decoder must still prove that each axiom occurrence has one
of these meanings at the current assignment. -/
inductive AxiomCase (T : c.Segment i k) : Prop → Prop where
  | K (P Q : Prop) : AxiomCase T (P → Q → P)
  | S (P Q R : Prop) : AxiomCase T ((P → Q → R) → (P → Q) → P → R)
  | classicalAx (P Q : Prop) : AxiomCase T ((¬ P → ¬ Q) → Q → P)
  | instantiate (X : Type) (P : X → Prop) (a : X) :
      AxiomCase T ((∀ x, P x) → P a)
  | distribute (X : Type) (P : Prop) (Q : X → Prop) :
      AxiomCase T ((∀ x, P → Q x) → P → ∀ x, Q x)
  | reflexive (x : D) : AxiomCase T (x = x)
  | replaceEq (x y : D) (P : D → Prop) :
      AxiomCase T (x = y → P x → P y)
  | iffDef (P Q : Prop) :
      AxiomCase T ((P ↔ Q) ↔ ((P → Q) ∧ (Q → P)))
  | ext (m : NatIn D) (hm : m < k) :
      AxiomCase T (∀ y z, T.At ((clock D).next m).val y →
        T.At ((clock D).next m).val z →
        (∀ x, T.At m.val x → (T.Inc m.val x y ↔ T.Inc m.val x z)) → y = z)
  | comp (m : NatIn D) (hm : m < k) (P : D → Prop)
      (dp : BDef (MemB D) (fun v : Fin 1 → D => P (v 0))) :
      AxiomCase T (∃ y, T.At ((clock D).next m).val y ∧
        ∀ x, T.At m.val x → (T.Inc m.val x y ↔ P x))

theorem AxiomCase.sound {T : c.Segment i k} {p : Prop} (a : AxiomCase T p) : p := by
  classical
  cases a with
  | K _ _ => exact fun h _ => h
  | S _ _ _ => exact fun h g x => h x (g x)
  | classicalAx _ _ => exact fun h q => not_not.mp (fun np => h np q)
  | instantiate _ _ x => exact fun h => h x
  | distribute _ _ _ => exact fun h a x => h x a
  | reflexive _ => rfl
  | replaceEq _ _ _ => exact fun e h => e ▸ h
  | iffDef _ _ => exact ⟨fun h => ⟨h.mp,h.mpr⟩,fun h => ⟨h.1,h.2⟩⟩
  | ext m hm => exact fun _ _ hy hz same => T.extensionality m hm hy hz same
  | comp m hm P dp => exact T.comprehension m hm P dp

end Chain

/-- Data read from a typed proof. The arithmetic decoder has to construct
these data, justify the base axiom readings, and establish both sentence
readouts for the same test. The bit readouts are the unraised and raised
sentences respectively. Neither a satisfaction table nor a soundness
principle is an input. -/
structure Fragment (c : Chain D) (t : ProofTrace D) where
  height : NatIn D
  varCount : NatIn D
  types : Typing D varCount height
  equalLabels : D
  memLabels : D
  test : Test c
  wellFormed : ∀ (i : NatIn D) (T : c.Segment i height) (A : Assignments T types)
    (B : Atoms A equalLabels memLabels), t.SyntaxOK B.table
  baseReading : ∀ (i : NatIn D) (T : c.Segment i height) (A : Assignments T types)
    (B : Atoms A equalLabels memLabels) (S : t.TruthTable A.domain B.table A.update),
    ∀ f : NatIn D, MemB D f.val t.baseSet → ∀ ρ, MemB D ρ A.domain →
      ∃ P : Prop, Chain.AxiomCase T P ∧ (ProofTrace.entry S.sat f.val ρ ↔ P)
  read : ∀ (i : NatIn D) (T : c.Segment i height) (A : Assignments T types)
    (B : Atoms A equalLabels memLabels) (S : t.TruthTable A.domain B.table A.update),
    ∀ k a b, k < t.width → t.instanceAt k a b → ∀ ρ, MemB D ρ A.domain →
      (ProofTrace.entry S.sat a.val ρ ↔ test.atLevel i k) ∧
      (ProofTrace.entry S.sat b.val ρ ↔ test.atLevel ((clock D).next i) k)

namespace Fragment
variable {c : Chain D} {t : ProofTrace D} (F : Fragment c t)

/-- Existence at every index, including every nonstandard index. -/
theorem realization (i : NatIn D) :
    Nonempty (t.Realization (F.test.atLevel i) (F.test.atLevel ((clock D).next i))) := by
  obtain ⟨T⟩ := c.segment i F.height
  obtain ⟨A⟩ := internalAssignments T F.types (c.tail_nonempty i)
  obtain ⟨B⟩ := internalAtoms A F.equalLabels F.memLabels
  let S := ProofTrace.buildTable A.domain B.table A.update (F.wellFormed i T A B)
  refine ⟨S.realize A.inhabited ?_ ?_ ?_⟩
  · intro f hf ρ hρ
    obtain ⟨P,ax,read⟩ := F.baseReading i T A B S f hf ρ hρ
    exact read.mpr ax.sound
  · exact fun k a b hk e ρ hρ => (F.read i T A B S k a b hk e ρ hρ).1
  · exact fun k a b hk e ρ hρ => (F.read i T A B S k a b hk e ρ hρ).2

/-- Decoded proof obstruction. It makes no claim of an arithmetic
translation of an NF tableau to this format. -/
theorem no_refutation (F : Fragment c t) : ¬ t.IsRefutation := by
  intro bad
  obtain ⟨i,agree⟩ := F.test.pair t.width
  obtain ⟨S⟩ := F.realization i
  exact ProofTrace.refutation_sound bad S agree

end Fragment

theorem typed_obstruction (hc : Ground.Consistent B) :
    ∃ (D : BM) (c : Chain D), ∀ t : ProofTrace D,
      Nonempty (Fragment c t) → ¬ t.IsRefutation := by
  obtain ⟨D⟩ := StrictHomogeneity.MacLane.source_consistency_iff.mp hc
  obtain ⟨c⟩ := chain_exists D
  exact ⟨D,c,fun _ h => h.elim (fun f => f.no_refutation)⟩

end BoffaF.Obstruction
