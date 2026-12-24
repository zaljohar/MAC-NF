import BoffaF.Assignments
import BoffaF.Satisfaction

/-!
# Atomic truth on a domain of assignments

The two label tables use (formula, first variable, second variable).
Only the assignment values of in-range variables are read. The resulting
truth table is cut down to the actual product, so an extraneous pair can
never count as an atomic label via ProofTrace.Reads.atom.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open ProofTrace

variable {D : BM}

/-- Strengthen a graph that is correct on A × B to one with no entries
outside A × B. -/
private theorem restrictedGraph (h : BaseProperties (MemB D)) (A B : D)
    (P : D → D → Prop) (bd : BDefRel (MemB D) P) :
    ∃ G, ∀ x y, entry G x y ↔ MemB D x A ∧ MemB D y B ∧ P x y := by
  obtain ⟨g, hg⟩ := graphCode h A B bd
  let Q : D → Prop := fun p =>
    ∃ x, MemB D x A ∧ ∃ y, MemB D y B ∧ ordered h.pair x y = p
  have bq : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) := by
    apply bdef_congr (bdef_ex (.constant A) (bdef_ex (.constant B)
      (bdef_ordered h.pair h.ext (.var 1) (.var 2) (.var 0))))
    intro v
    rfl
  obtain ⟨G, hG⟩ := boundedCut h g Q bq
  refine ⟨G, ?_⟩
  intro x y
  change MemB D (ordered h.pair x y) G ↔ _
  rw [hG]
  constructor
  · rintro ⟨e, a, ha, b, hb, eq⟩
    have ab : (a, b) = (x, y) :=
      ordered_injective h.pair (a₁ := (a,b)) (a₂ := (x,y)) eq
    have hx : MemB D x A := (show a = x from congrArg Prod.fst ab) ▸ ha
    have hy : MemB D y B := (show b = y from congrArg Prod.snd ab) ▸ hb
    exact ⟨hx, hy, (hg x y hx hy).1 e⟩
  · rintro ⟨hx, hy, t⟩
    exact ⟨(hg x y hx hy).2 t, x, hx, y, hy, rfl⟩

variable {h : BaseProperties (MemB D)} {r : D} {w : NatIn D → Set D}
  {m k : NatIn D} {T : Tower D h r w k}

private theorem labelDef (G : D) {n : ℕ} (f i j : Atom D n) :
    BDef (MemB D) (fun v =>
      triple G (f.eval id v) (i.eval id v) (j.eval id v)) :=
  bdef_subst (tripleDef G) ![f,i,j]

private theorem readDef (h : BaseProperties (MemB D)) {n : ℕ} (ρ i x : Atom D n) :
    BDef (MemB D) (fun v => entry (ρ.eval id v) (i.eval id v) (x.eval id v)) :=
  Iteration.entryDef h ρ i x

/-- Membership at the top level has no meaning in a tower of height k.
The strict bound on t excludes a read of a nonexistent transition. -/
def AtomicValue (T : Tower D h r w k) (L : Typing D m k) (E M : D)
    (f : NatIn D) (ρ : D) : Prop :=
  ∃ i : NatIn D, i < m ∧ ∃ j : NatIn D, j < m ∧
    ∃ x, MemB D x r ∧ ∃ y, MemB D y r ∧
      entry ρ i.val x ∧ entry ρ j.val y ∧
        ((triple E f.val i.val j.val ∧ x = y) ∨
         (triple M f.val i.val j.val ∧
           ∃ t : NatIn D, t < k ∧ L.rel i.val t.val ∧ T.Inc t.val x y))

namespace AtomConstruction
variable (T : Tower D h r w k) (L : Typing D m k) (E M : D)

def Lower (i x y : D) : Prop :=
  ∃ t, MemB D t k.val ∧ L.rel i t ∧ T.Inc t x y

theorem lowerDef :
    BDef (MemB D) (fun v : Fin 3 → D => Lower T L (v 0) (v 1) (v 2)) := by
  apply bdef_congr (bdef_ex (.constant k.val)
    (bdef_and (bdef_rel_apply L.bounded (.var 0) (.var 3))
      (T.incDef (.var 3) (.var 1) (.var 2))))
  intro v
  rfl

def Raw (f ρ : D) : Prop :=
  ∃ i, MemB D i m.val ∧ ∃ j, MemB D j m.val ∧
    ∃ x, MemB D x r ∧ ∃ y, MemB D y r ∧
      entry ρ i x ∧ entry ρ j y ∧
        ((triple E f i j ∧ x = y) ∨ (triple M f i j ∧ Lower T L i x y))

theorem rawDef : BDefRel (MemB D) (Raw T L E M) := by
  have body : BDef (MemB D) (fun v : Fin 6 → D =>
      entry (v 1) (v 2) (v 4) ∧ entry (v 1) (v 3) (v 5) ∧
        ((triple E (v 0) (v 2) (v 3) ∧ v 4 = v 5) ∨
         (triple M (v 0) (v 2) (v 3) ∧ Lower T L (v 2) (v 4) (v 5)))) := by
    exact bdef_and (readDef h (.var 1) (.var 2) (.var 4))
      (bdef_and (readDef h (.var 1) (.var 3) (.var 5))
        (bdef_or (bdef_and (labelDef E (.var 0) (.var 2) (.var 3))
          (bdef_eq (.var 4) (.var 5)))
          (bdef_and (labelDef M (.var 0) (.var 2) (.var 3))
            (bdef_subst (lowerDef T L) ![.var 2, .var 4, .var 5]))))
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant m.val) (bdef_ex (.constant m.val)
    (bdef_ex (.constant r) (bdef_ex (.constant r) body))))
  intro v
  rfl

theorem meaning (f : NatIn D) (ρ : D) :
    Raw T L E M f.val ρ ↔ AtomicValue T L E M f ρ := by
  constructor
  · rintro ⟨i, hi, j, hj, x, hx, y, hy, ex, ey, bit⟩
    let a : NatIn D := ⟨i, NatIn.below_is_number m i hi⟩
    let b : NatIn D := ⟨j, NatIn.below_is_number m j hj⟩
    refine ⟨a, (NatIn.lt_iff a m).2 hi, b, (NatIn.lt_iff b m).2 hj, x, hx, y, hy,
      ex, ey, ?_⟩
    rcases bit with eq | ⟨label, t, ht, typ, inc⟩
    · exact .inl eq
    · let u : NatIn D := ⟨t, NatIn.below_is_number k t ht⟩
      exact .inr ⟨label, u, (NatIn.lt_iff u k).2 ht, typ, inc⟩
  · rintro ⟨i, hi, j, hj, x, hx, y, hy, ex, ey, bit⟩
    refine ⟨i.val, (NatIn.lt_iff i m).1 hi, j.val, (NatIn.lt_iff j m).1 hj, x, hx, y, hy,
      ex, ey, ?_⟩
    rcases bit with eq | ⟨label, t, ht, typ, inc⟩
    · exact .inl eq
    · exact .inr ⟨label, t.val, (NatIn.lt_iff t k).1 ht, typ, inc⟩

end AtomConstruction

variable {L : Typing D m k}

structure Atoms (A : Assignments T L) (E M : D) where
  table : D
  spec : ∀ (f : NatIn D) ρ, MemB D ρ A.domain →
    (entry table f.val ρ ↔ AtomicValue T L E M f ρ)
  guarded : ∀ f ρ, entry table f ρ →
    MemB D f (NatIn.omegaSet D) ∧ MemB D ρ A.domain

open AtomConstruction in
theorem internalAtoms (A : Assignments T L) (E M : D) : Nonempty (Atoms A E M) := by
  obtain ⟨G, hg⟩ := restrictedGraph h (NatIn.omegaSet D) A.domain
    (Raw T L E M) (rawDef T L E M)
  refine ⟨⟨G, ?_, ?_⟩⟩
  · intro f ρ hρ
    rw [hg, and_iff_right (NatIn.mem f), and_iff_right hρ]
    exact meaning T L E M f ρ
  · intro f ρ e
    obtain ⟨hf, hρ, _⟩ := (hg f ρ).1 e
    exact ⟨hf, hρ⟩

/-- Given a membership label, typed variables and a true incidence,
the graph entry is available to the internal truth recursion. -/
theorem Atoms.of_membership {A : Assignments T L} {E M : D} (a : Atoms A E M)
    {f i j t : NatIn D} {ρ x y : D} (hρ : MemB D ρ A.domain)
    (hi : i < m) (hj : j < m) (ht : t < k) (label : triple M f.val i.val j.val)
    (ti : L.rel i.val t.val)
    (hx : T.At t.val x) (hy : T.At ((NatIn.clock D).next t).val y)
    (ex : entry ρ i.val x) (ey : entry ρ j.val y) (inc : T.Inc t.val x y) :
    entry a.table f.val ρ := by
  exact (a.spec f ρ hρ).2 ⟨i, hi, j, hj, x, T.inside _ _ hx, y, T.inside _ _ hy,
    ex, ey, .inr ⟨label, t, ht, ti, inc⟩⟩

theorem Atoms.of_equality {A : Assignments T L} {E M : D} (a : Atoms A E M)
    {f i j : NatIn D} {ρ x : D} (hρ : MemB D ρ A.domain)
    (hi : i < m) (hj : j < m) (label : triple E f.val i.val j.val)
    (hx : MemB D x r) (ex : entry ρ i.val x) (ey : entry ρ j.val x) :
    entry a.table f.val ρ :=
  (a.spec f ρ hρ).2 ⟨i, hi, j, hj, x, hx, x, hx, ex, ey, .inl ⟨label, rfl⟩⟩

end BoffaF.Obstruction
