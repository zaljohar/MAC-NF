import BoffaF.Naturals

/-!
# Soundness of internal Hilbert derivations with ambiguity premises

A line number or formula label is an element of the model's omega. The
line graph, syntax relations and truth table are sets of the model.
The proof of soundness takes the least line with a false conclusion
using bounded Separation in that model. There is no recursion on the
external natural numbers and no assumption of standard proof length.

The format below describes a decoded derivation. Its relations record
the local syntax of the formulas occurring in the proof. Constructing
this data from a specific arithmetic proof predicate, and constructing
its satisfaction table from a tower, are separate tasks.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

/-- Indices start at zero. Formula codes and variable labels lie in omega.
The syntactic tables have the following columns.

* lines — line number, formula
* impForms and iffForms — left child, right child, compound formula
* allForms — variable, body, universally quantified formula
* ambiguity — index, sentence, raised sentence

The axiom set contains the ordinary theory and logical axioms used in
the proof, with the ambiguity premises handled by their own rule.
-/
structure ProofTrace (D : BM) where
  last : NatIn D
  width : NatIn D
  bot : NatIn D
  lines : D
  baseSet : D
  impForms : D
  iffForms : D
  allForms : D
  ambiguity : D

namespace ProofTrace

variable {D : BM}

private theorem baseProps (D : BM) : BaseProperties (MemB D) := by
  obtain ⟨h, _⟩ := model_shift D
  exact h

/-- Membership of a Kuratowski pair in a table. -/
def entry (G x y : D) : Prop :=
  MemB D (ordered (baseProps D).pair x y) G

/-- Membership of the triple (x,(y,z)). -/
def triple (G x y z : D) : Prop :=
  entry G x (ordered (baseProps D).pair y z)

theorem bounded_entry (G : D) : BDefRel (MemB D) (entry G) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant G)
    (bdef_ordered (baseProps D).pair (baseProps D).ext (.var 0) (.var 1) (.var 2)))
  intro v
  change (∃ z, MemB D z G ∧ ordered (baseProps D).pair (v 0) (v 1) = z) ↔
    MemB D (ordered (baseProps D).pair (v 0) (v 1)) G
  exact ⟨fun ⟨_, hz, e⟩ => e.symm ▸ hz, fun h => ⟨_, h, rfl⟩⟩

variable (t : ProofTrace D)

def line (i f : NatIn D) : Prop := entry t.lines i.val f.val

def impForm (a b f : NatIn D) : Prop := triple t.impForms a.val b.val f.val

def iffForm (a b f : NatIn D) : Prop := triple t.iffForms a.val b.val f.val

def allForm (v a f : NatIn D) : Prop := triple t.allForms v.val a.val f.val

def instanceAt (k a b : NatIn D) : Prop := triple t.ambiguity k.val a.val b.val

/-- Earlier lines justify modus ponens and generalization. Ambiguity is
available only for one of the listed pairs of sentences. -/
def Justified (i f : NatIn D) : Prop :=
  MemB D f.val t.baseSet ∨
  (∃ k a b, k < t.width ∧ t.instanceAt k a b ∧ t.iffForm a b f) ∨
  (∃ j l a g, j < i ∧ l < i ∧ t.line j a ∧ t.line l g ∧ t.impForm a f g) ∨
  (∃ j v a, j < i ∧ t.line j a ∧ t.allForm v a f)

structure IsDerivation : Prop where
  complete : ∀ i, i ≤ t.last → ∃! f, t.line i f
  rule : ∀ i f, i ≤ t.last → t.line i f → t.Justified i f

structure IsRefutation : Prop extends IsDerivation t where
  conclusion : t.line t.last t.bot

/-- The validity condition for an open formula quantifies over every
assignment in the internal domain U. -/
def Valid (U sat f : D) : Prop := ∀ ρ, MemB D ρ U → entry sat f ρ

/-- A local truth table for the proof. The ternary update relation records
the admissible changes to an assignment at a variable. The bit readouts
for ambiguity premises are independent of the current assignment because
the two formulas are sentences. -/
structure Realization (left right : NatIn D → Prop) where
  domain : D
  sat : D
  update : D
  inhabited : ∃ ρ, MemB D ρ domain
  bottom : ∀ ρ, MemB D ρ domain → ¬ entry sat t.bot.val ρ
  axiomTruth : ∀ f : NatIn D, MemB D f.val t.baseSet → Valid domain sat f.val
  implication : ∀ a b f, t.impForm a b f → ∀ ρ, MemB D ρ domain →
    (entry sat f.val ρ ↔ (entry sat a.val ρ → entry sat b.val ρ))
  biconditional : ∀ a b f, t.iffForm a b f → ∀ ρ, MemB D ρ domain →
    (entry sat f.val ρ ↔ (entry sat a.val ρ ↔ entry sat b.val ρ))
  universal : ∀ v a f, t.allForm v a f → ∀ ρ, MemB D ρ domain →
    (entry sat f.val ρ ↔ ∀ τ, MemB D τ domain → triple update v.val ρ τ → entry sat a.val τ)
  readLeft : ∀ k a b, k < t.width → t.instanceAt k a b →
    ∀ ρ, MemB D ρ domain → (entry sat a.val ρ ↔ left k)
  readRight : ∀ k a b, k < t.width → t.instanceAt k a b →
    ∀ ρ, MemB D ρ domain → (entry sat b.val ρ ↔ right k)

theorem bounded_valid (U sat : D) :
    BDef (MemB D) (fun v : Fin 1 → D => Valid U sat (v 0)) := by
  apply bdef_congr (bdef_all (.constant U)
    (bdef_rel_apply (bounded_entry sat) (.var 0) (.var 1)))
  intro v
  rfl

/-- This is the only predicate on lines needed for the induction.
Every quantifier is bounded by omega or the assignment domain. -/
def BadLine (U sat x : D) : Prop :=
  MemB D x ((NatIn.clock D).next t.last).val ∧
    ∃ f, MemB D f (NatIn.omegaSet D) ∧ entry t.lines x f ∧ ¬ Valid U sat f

theorem bounded_bad (U sat : D) :
    BDef (MemB D) (fun v : Fin 1 → D => t.BadLine U sat (v 0)) := by
  apply bdef_congr (bdef_and
    (bdef_mem (.var 0) (.constant ((NatIn.clock D).next t.last).val))
    (bdef_ex (.constant (NatIn.omegaSet D))
      (bdef_and (bdef_rel_apply (bounded_entry t.lines) (.var 0) (.var 1))
        (bdef_not (bdef_subst (bounded_valid U sat) ![.var 1])))))
  intro v
  rfl

theorem bad_iff (U sat : D) (i : NatIn D) :
    t.BadLine U sat i.val ↔
      i ≤ t.last ∧ ∃ f : NatIn D, t.line i f ∧ ¬ Valid U sat f.val := by
  unfold BadLine
  rw [← NatIn.lt_iff i ((NatIn.clock D).next t.last), NatIn.lt_next_iff]
  constructor
  · rintro ⟨hi, f, hf, hline, hbad⟩
    exact ⟨hi, ⟨f, (NatIn.mem_omega f).1 hf⟩, hline, hbad⟩
  · rintro ⟨hi, f, hline, hbad⟩
    exact ⟨hi, f.val, NatIn.mem f, hline, hbad⟩

variable {t} {left right : NatIn D → Prop}

/-- Each justification preserves validity. In particular, modus ponens
uses the pointwise truth clause before quantifying over assignments. -/
theorem local_sound (r : t.Realization left right)
    (agree : ∀ k, k < t.width → (left k ↔ right k)) {i f : NatIn D}
    (rule : t.Justified i f)
    (earlier : ∀ j a, j < i → t.line j a → Valid r.domain r.sat a.val) :
    Valid r.domain r.sat f.val := by
  rcases rule with ax | ⟨k, a, b, hk, hab, hf⟩ |
    ⟨j, l, a, g, hj, hl, ha, hg, hsg⟩ | ⟨j, v, a, hj, ha, hf⟩
  · exact r.axiomTruth f ax
  · intro ρ hρ
    apply (r.biconditional a b f hf ρ hρ).2
    exact (r.readLeft k a b hk hab ρ hρ).trans
      ((agree k hk).trans (r.readRight k a b hk hab ρ hρ).symm)
  · intro ρ hρ
    exact (r.implication a f g hsg ρ hρ).1 (earlier l g hl hg ρ hρ)
      (earlier j a hj ha ρ hρ)
  · intro ρ hρ
    exact (r.universal v a f hf ρ hρ).2 (fun τ hτ _ => earlier j a hj ha τ hτ)

/-- Soundness for all lines, including lines at nonstandard indices. -/
theorem derivation_sound (proof : t.IsDerivation) (r : t.Realization left right)
    (agree : ∀ k, k < t.width → (left k ↔ right k))
    (i f : NatIn D) (hi : i ≤ t.last) (hf : t.line i f) :
    Valid r.domain r.sat f.val := by
  classical
  by_contra hbad
  have fail : t.BadLine r.domain r.sat i.val :=
    (t.bad_iff _ _ i).2 ⟨hi, f, hf, hbad⟩
  obtain ⟨j, hj, least⟩ := NatIn.minimum (t.BadLine r.domain r.sat)
    (t.bounded_bad r.domain r.sat) ⟨i, fail⟩
  obtain ⟨hjl, g, hg, hfalse⟩ := (t.bad_iff _ _ j).1 hj
  apply hfalse
  apply local_sound r agree (proof.rule j g hjl hg)
  intro m a hm ha
  by_contra hwrong
  exact (not_le_of_gt hm) (least m ((t.bad_iff _ _ m).2
    ⟨hm.le.trans hjl, a, ha, hwrong⟩))

/-- The conclusion of a refutation is false at every assignment. -/
theorem refutation_sound (bad : t.IsRefutation) (r : t.Realization left right)
    (agree : ∀ k, k < t.width → (left k ↔ right k)) : False := by
  obtain ⟨ρ, hρ⟩ := r.inhabited
  exact r.bottom ρ hρ (derivation_sound bad.toIsDerivation r agree
    t.last t.bot le_rfl bad.conclusion ρ hρ)

/-- Interface for the soundness field of the obstruction's truth tables. -/
theorem separates
    (witness : ∃ t : ProofTrace D, t.IsRefutation ∧ Nonempty (t.Realization left right))
    (agree : ∀ k, left k ↔ right k) : False := by
  obtain ⟨t, bad, ⟨r⟩⟩ := witness
  exact refutation_sound bad r (fun k _ => agree k)

end ProofTrace
end BoffaF.Obstruction
