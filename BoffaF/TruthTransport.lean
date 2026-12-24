import BoffaF.Satisfaction

/-!
# Transport of truth between internal assignment structures

Bounded back-and-forth relations need not be functions. Preserving each
atomic truth value and matching changes of assignment in both directions
suffices. The least disagreement argument ranges over the full internal
omega. For an external automorphism, first pull back the target table as
a single internal set. This avoids Separation in the expanded language.
-/

namespace BoffaF.Obstruction.ProofTrace
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

variable {D : BM}

/-- U and V are assignment domains, A and B atomic truth tables, and W
and Z the tables of permitted changes at one variable. -/
structure BackAndForth (U A W V B Z : D) (R : D → D → Prop) : Prop where
  bounded : BDefRel (MemB D) R
  atoms : ∀ ρ σ, MemB D ρ U → MemB D σ V → R ρ σ →
    ∀ f : NatIn D, entry A f.val ρ ↔ entry B f.val σ
  forth : ∀ ρ σ, MemB D ρ U → MemB D σ V → R ρ σ →
    ∀ (v : NatIn D) τ, MemB D τ U → triple W v.val ρ τ →
      ∃ η, MemB D η V ∧ triple Z v.val σ η ∧ R τ η
  back : ∀ ρ σ, MemB D ρ U → MemB D σ V → R ρ σ →
    ∀ (v : NatIn D) η, MemB D η V → triple Z v.val σ η →
      ∃ τ, MemB D τ U ∧ triple W v.val ρ τ ∧ R τ η

theorem BackAndForth.identity (U A W : D) : BackAndForth U A W U A W Eq := by
  constructor
  · exact bdef_eq (.var 0) (.var 1)
  · intro ρ σ _ _ e f
    subst σ
    exact Iff.rfl
  · intro ρ σ _ _ e v τ hτ hu
    subst σ
    exact ⟨τ, hτ, hu, rfl⟩
  · intro ρ σ _ _ e v τ hτ hu
    subst σ
    exact ⟨τ, hτ, hu, rfl⟩

variable {t : ProofTrace D} {U A W V B Z : D} {R : D → D → Prop}

namespace TruthTable

private def Agree (T : t.TruthTable U A W) (S : t.TruthTable V B Z)
    (R : D → D → Prop) (f : D) : Prop :=
  ∀ ρ, MemB D ρ U → ∀ σ, MemB D σ V → R ρ σ →
    (entry T.sat f ρ ↔ entry S.sat f σ)

private theorem bounded_disagreement (T : t.TruthTable U A W) (S : t.TruthTable V B Z)
    (br : BDefRel (MemB D) R) :
    BDef (MemB D) (fun v : Fin 1 → D => ¬ Agree T S R (v 0)) := by
  apply bdef_congr (bdef_not (bdef_all (.constant U) (bdef_all (.constant V)
    (bdef_imp (bdef_rel_apply br (.var 1) (.var 2))
      (bdef_iff (bdef_rel_apply (bounded_entry T.sat) (.var 0) (.var 1))
        (bdef_rel_apply (bounded_entry S.sat) (.var 0) (.var 2)))))))
  intro v
  rfl

/-- One step of the back-and-forth argument. The bound is a label of
the model, and only labels strictly below it are used. -/
private theorem step (T : t.TruthTable U A W) (S : t.TruthTable V B Z)
    (ok : t.SyntaxOK A) (bf : BackAndForth U A W V B Z R)
    (f : NatIn D) (prior : ∀ a : NatIn D, a < f → Agree T S R a.val) :
    Agree T S R f.val := by
  classical
  intro ρ hρ σ hσ hr
  have child (a : NatIn D) (ha : a < f) :
      entry T.sat a.val ρ ↔ entry S.sat a.val σ :=
    prior a ha ρ hρ σ hσ hr
  by_cases hi : ∃ a b, t.impForm a b f
  · obtain ⟨a, b, hab⟩ := hi
    obtain ⟨ha, hb⟩ := ok.imp_lt a b f hab
    exact (T.implication a b f hab ρ hρ).trans
      ((imp_congr (child a ha) (child b hb)).trans (S.implication a b f hab σ hσ).symm)
  by_cases hb : ∃ a b, t.iffForm a b f
  · obtain ⟨a, b, hab⟩ := hb
    obtain ⟨ha, hb⟩ := ok.iff_lt a b f hab
    exact (T.biconditional a b f hab ρ hρ).trans
      ((iff_congr (child a ha) (child b hb)).trans (S.biconditional a b f hab σ hσ).symm)
  by_cases hu : ∃ v a, t.allForm v a f
  · obtain ⟨v, a, hva⟩ := hu
    have ha := ok.all_lt v a f hva
    refine (T.universal v a f hva ρ hρ).trans
      (Iff.trans ?_ (S.universal v a f hva σ hσ).symm)
    constructor
    · intro h η hη hz
      obtain ⟨τ, hτ, hw, related⟩ := bf.back ρ σ hρ hσ hr v η hη hz
      exact (prior a ha τ hτ η hη related).1 (h τ hτ hw)
    · intro h τ hτ hw
      obtain ⟨η, hη, hz, related⟩ := bf.forth ρ σ hρ hσ hr v τ hτ hw
      exact (prior a ha τ hτ η hη related).2 (h η hη hz)
  have ni : ∀ a b, ¬ t.impForm a b f := fun a b h => hi ⟨a,b,h⟩
  have nb : ∀ a b, ¬ t.iffForm a b f := fun a b h => hb ⟨a,b,h⟩
  have nu : ∀ v a, ¬ t.allForm v a f := fun v a h => hu ⟨v,a,h⟩
  exact (T.atomic f ni nb nu ρ hρ).trans
    ((bf.atoms ρ σ hρ hσ hr f).trans (S.atomic f ni nb nu σ hσ).symm)

/-- Internal labels can be nonstandard. There is no external structural
induction on the formula tree. -/
theorem transport (T : t.TruthTable U A W) (S : t.TruthTable V B Z)
    (ok : t.SyntaxOK A) (bf : BackAndForth U A W V B Z R)
    (f : NatIn D) (ρ σ : D) (hρ : MemB D ρ U) (hσ : MemB D σ V) (hr : R ρ σ) :
    entry T.sat f.val ρ ↔ entry S.sat f.val σ := by
  classical
  by_contra bad
  have hn : ¬ Agree T S R f.val := fun e => bad (e ρ hρ σ hσ hr)
  obtain ⟨n, diff, least⟩ := NatIn.minimum (fun x => ¬ Agree T S R x)
    (bounded_disagreement T S bf.bounded) ⟨f, hn⟩
  apply diff
  apply step T S ok bf n
  intro a ha
  by_contra smaller
  exact not_le_of_gt ha (least a smaller)

/-- Uniqueness is on the product of labels and assignments. Two graphs
may still differ away from that product. -/
theorem unique (T S : t.TruthTable U A W) (ok : t.SyntaxOK A)
    (f : NatIn D) (ρ : D) (hρ : MemB D ρ U) :
    entry T.sat f.val ρ ↔ entry S.sat f.val ρ :=
  T.transport S ok (BackAndForth.identity U A W) f ρ ρ hρ hρ rfl

end TruthTable

/-! ## Pulling an external automorphism through a truth table -/

section Automorphism

variable (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)

private theorem map_ordered (h : BaseProperties (MemB D)) (x y : D)
    (preserves : ∀ a b, MemB D (j a) (j b) ↔ MemB D a b) :
    ordered h.pair (j x) (j y) = j (ordered h.pair x y) := by
  have pair_map (a b : D) : pair h.pair (j a) (j b) = j (pair h.pair a b) := by
    apply h.ext
    intro t
    obtain ⟨z, rfl⟩ := j.surjective t
    rw [pair_mem h.pair, preserves, pair_mem h.pair]
    exact or_congr j.injective.eq_iff j.injective.eq_iff
  unfold ordered sing
  rw [pair_map x x, pair_map x y, pair_map]

include hj in
theorem entry_map (G x y : D) : entry (j G) (j x) (j y) ↔ entry G x y := by
  obtain ⟨h, _⟩ := model_shift D
  change MemB D (ordered h.pair (j x) (j y)) (j G) ↔ MemB D (ordered h.pair x y) G
  rw [map_ordered j h x y hj, hj]

include hj in
theorem triple_map (G x y z : D) :
    triple (j G) (j x) (j y) (j z) ↔ triple G x y z := by
  obtain ⟨h, _⟩ := model_shift D
  change entry (j G) (j x) (ordered h.pair (j y) (j z)) ↔
    entry G x (ordered h.pair y z)
  rw [map_ordered j h y z hj, entry_map j hj]

/-- Apply j to the stored syntax as a whole. The induced action on
internal numbers is used for the explicit numeric fields. -/
noncomputable def image (t : ProofTrace D) : ProofTrace D where
  last := (NatIn.shift D j hj).act t.last
  width := (NatIn.shift D j hj).act t.width
  bot := (NatIn.shift D j hj).act t.bot
  lines := j t.lines
  baseSet := j t.baseSet
  impForms := j t.impForms
  iffForms := j t.iffForms
  allForms := j t.allForms
  ambiguity := j t.ambiguity

private theorem imp_map (a b f : NatIn D) :
    (t.image j hj).impForm ((NatIn.shift D j hj).act a) ((NatIn.shift D j hj).act b)
      ((NatIn.shift D j hj).act f) ↔ t.impForm a b f :=
  triple_map j hj t.impForms _ _ _

private theorem iff_map (a b f : NatIn D) :
    (t.image j hj).iffForm ((NatIn.shift D j hj).act a) ((NatIn.shift D j hj).act b)
      ((NatIn.shift D j hj).act f) ↔ t.iffForm a b f :=
  triple_map j hj t.iffForms _ _ _

private theorem all_map (v a f : NatIn D) :
    (t.image j hj).allForm ((NatIn.shift D j hj).act v) ((NatIn.shift D j hj).act a)
      ((NatIn.shift D j hj).act f) ↔ t.allForm v a f :=
  triple_map j hj t.allForms _ _ _

include hj in
private theorem pull_entry (G x y : D) :
    entry (j.symm G) x y ↔ entry G (j x) (j y) := by
  have e := (entry_map j hj (j.symm G) x y).symm
  rw [j.apply_symm_apply] at e
  exact e

/-- The inverse image of the entire internal truth graph satisfies the
source clauses. Only the atomic clause needs surjectivity on the formula
indices, to exclude additional constructors at the transported label. -/
noncomputable def TruthTable.pullback
    (S : (t.image j hj).TruthTable (j U) (j A) (j W)) : t.TruthTable U A W := by
  let J := NatIn.shift D j hj
  refine ⟨j.symm S.sat, ?_, ?_, ?_, ?_, ?_⟩
  · intro f ni nb nu ρ hρ
    have hi : ∀ a b, ¬ (t.image j hj).impForm a b (J.act f) := by
      intro a b
      obtain ⟨x, rfl⟩ := J.onto a
      obtain ⟨y, rfl⟩ := J.onto b
      exact fun h => ni x y ((imp_map (t := t) j hj x y f).1 h)
    have hb : ∀ a b, ¬ (t.image j hj).iffForm a b (J.act f) := by
      intro a b
      obtain ⟨x, rfl⟩ := J.onto a
      obtain ⟨y, rfl⟩ := J.onto b
      exact fun h => nb x y ((iff_map (t := t) j hj x y f).1 h)
    have hu : ∀ v a, ¬ (t.image j hj).allForm v a (J.act f) := by
      intro v a
      obtain ⟨x, rfl⟩ := J.onto v
      obtain ⟨y, rfl⟩ := J.onto a
      exact fun h => nu x y ((all_map (t := t) j hj x y f).1 h)
    exact (pull_entry j hj S.sat f.val ρ).trans
      ((S.atomic (J.act f) hi hb hu (j ρ) ((hj _ _).2 hρ)).trans (entry_map j hj A f.val ρ))
  · intro ρ hρ h
    exact S.bottom (j ρ) ((hj _ _).2 hρ) ((pull_entry j hj S.sat t.bot.val ρ).1 h)
  · intro a b f hab ρ hρ
    have e := S.implication (J.act a) (J.act b) (J.act f)
      ((imp_map (t := t) j hj a b f).2 hab) (j ρ) ((hj _ _).2 hρ)
    exact (pull_entry j hj S.sat f.val ρ).trans (e.trans
      (imp_congr (pull_entry j hj S.sat a.val ρ).symm (pull_entry j hj S.sat b.val ρ).symm))
  · intro a b f hab ρ hρ
    have e := S.biconditional (J.act a) (J.act b) (J.act f)
      ((iff_map (t := t) j hj a b f).2 hab) (j ρ) ((hj _ _).2 hρ)
    exact (pull_entry j hj S.sat f.val ρ).trans (e.trans
      (iff_congr (pull_entry j hj S.sat a.val ρ).symm (pull_entry j hj S.sat b.val ρ).symm))
  · intro v a f hva ρ hρ
    have e := S.universal (J.act v) (J.act a) (J.act f)
      ((all_map (t := t) j hj v a f).2 hva) (j ρ) ((hj _ _).2 hρ)
    refine (pull_entry j hj S.sat f.val ρ).trans (e.trans ?_)
    constructor
    · intro h τ hτ hw
      exact (pull_entry j hj S.sat a.val τ).2
        (h (j τ) ((hj _ _).2 hτ) ((triple_map j hj W v.val ρ τ).2 hw))
    · intro h η hη hz
      obtain ⟨τ, rfl⟩ := j.surjective η
      exact (pull_entry j hj S.sat a.val τ).1
        (h τ ((hj _ _).1 hη) ((triple_map j hj W v.val ρ τ).1 hz))

/-- A truth table at the transported syntax need not have been chosen
equivariantly. Uniqueness on the source product forces equivariance
of the truth values themselves. -/
theorem TruthTable.automorphism (T : t.TruthTable U A W)
    (S : (t.image j hj).TruthTable (j U) (j A) (j W))
    (ok : t.SyntaxOK A) (f : NatIn D) (ρ : D) (hρ : MemB D ρ U) :
    entry T.sat f.val ρ ↔ entry S.sat ((NatIn.shift D j hj).act f).val (j ρ) :=
  (T.unique (TruthTable.pullback (t := t) (U := U) (A := A) (W := W) j hj S) ok f ρ hρ).trans
    (pull_entry j hj S.sat f.val ρ)

end Automorphism

end BoffaF.Obstruction.ProofTrace
