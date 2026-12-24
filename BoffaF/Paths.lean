import BoffaF.Naturals
import BoffaF.Graph

/-!
# Iterating the bounded power graph in a model of Boffa–MacLane

The closure construction below is internal.  The sets ranged over by the
intersection are subsets of one graph on the model's ω and a fixed set V.
A cut in the product gives the converse inclusion in the recursion equation.
Uniqueness of the endpoint, invariance under the shift and the minimum
principles are proved using pure bounded formulas with parameters.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.CoherentTagged
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

namespace Iteration

variable {D : BM}

def entry (h : BaseProperties (MemB D)) (g i y : D) : Prop :=
  MemB D (ordered h.pair i y) g

theorem entryDef (h : BaseProperties (MemB D)) {n : ℕ} (g i y : Atom D n) :
    BDef (MemB D) (fun v => entry h (g.eval id v) (i.eval id v) (y.eval id v)) := by
  apply bdef_congr (bdef_ex g (bdef_ordered h.pair h.ext
    (i.rename Fin.castSucc) (y.rename Fin.castSucc) (.var (Fin.last n))))
  intro v
  have e (x : D) : Fin.snoc v x ∘ Fin.castSucc = v := by funext t; simp
  simp only [Atom.eval_rename, e]
  have last (x : D) :
      (Atom.var (Fin.last n) : Atom D (n+1)).eval id (Fin.snoc v x) = x := by
    simp [Atom.eval]
  simp only [last]
  unfold entry
  exact ⟨fun ⟨_, hq, eq⟩ => eq.symm ▸ hq, fun hq => ⟨_, hq, rfl⟩⟩

variable (V : D) (A : D → Prop) (F : D → D → Prop)

def Closed (P : D → D → Prop) : Prop :=
  (∀ y, MemB D y V → A y → P (NatIn.clock D).zero.val y) ∧
  (∀ i, MemB D i (NatIn.omegaSet D) → ∀ k, MemB D k (NatIn.omegaSet D) →
    Successor (MemB D) i k → ∀ x, MemB D x V → ∀ y, MemB D y V →
    P i x → F x y → P k y)

variable (ha : BDef (MemB D) (fun v : Fin 1 → D => A (v 0)))
  (hf : BDefRel (MemB D) F)

include ha hf in
theorem closedDef (h : BaseProperties (MemB D)) :
    BDef (MemB D) (fun v : Fin 1 → D => Closed V A F (entry h (v 0))) := by
  let O := NatIn.omegaSet D
  apply bdef_congr (bdef_and
    (bdef_all (.constant V)
      (bdef_imp (bdef_subst ha ![.var 1])
        (entryDef h (.var 0) (.constant (NatIn.clock D).zero.val) (.var 1))))
    (bdef_all (.constant O) (bdef_all (.constant O)
      (bdef_imp (bdef_rel_apply (NatIn.bdef_successor D) (.var 1) (.var 2))
        (bdef_all (.constant V) (bdef_all (.constant V)
          (bdef_imp (entryDef h (.var 0) (.var 1) (.var 3))
            (bdef_imp (bdef_rel_apply hf (.var 3) (.var 4))
              (entryDef h (.var 0) (.var 2) (.var 4))))))))))
  intro v
  rfl

/-- The one-step image of a relation, with all the seeds included. -/
def extendOnce (R : D → D → Prop) (k y : D) : Prop :=
  (k = (NatIn.clock D).zero.val ∧ A y) ∨
  (∃ i, MemB D i (NatIn.omegaSet D) ∧ Successor (MemB D) i k ∧
    ∃ x, MemB D x V ∧ R i x ∧ F x y)

include ha hf in
theorem extendDef {R : D → D → Prop} (hr : BDefRel (MemB D) R) :
    BDefRel (MemB D) (extendOnce V A F R) := by
  unfold BDefRel
  apply bdef_congr (bdef_or
    (bdef_and (bdef_eq (.var 0) (.constant (NatIn.clock D).zero.val))
      (bdef_subst ha ![.var 1]))
    (bdef_ex (.constant (NatIn.omegaSet D))
      (bdef_and (bdef_rel_apply (NatIn.bdef_successor D) (.var 2) (.var 0))
        (bdef_ex (.constant V) (bdef_and (bdef_rel_apply hr (.var 2) (.var 3))
          (bdef_rel_apply hf (.var 3) (.var 1)))))))
  intro v
  rfl

theorem next_ne_zero (i : NatIn D) :
    ((NatIn.clock D).next i).val ≠ (NatIn.clock D).zero.val := by
  intro eq
  have m := (NatIn.successor i i.val).2 (Or.inr rfl)
  rw [eq] at m
  exact NatIn.zero _ m

end Iteration

open Iteration in
/-- Bounded internal iteration of a possibly partial, multivalued relation.
The result is uniformly definable on the full internal number domain. -/
theorem internalIteration (D : BM) (h : BaseProperties (MemB D)) (V : D)
    (A : D → Prop) (F : D → D → Prop)
    (ha : BDef (MemB D) (fun v : Fin 1 → D => A (v 0)))
    (hf : BDefRel (MemB D) F) :
    ∃ R : D → D → Prop, BDefRel (MemB D) R ∧
      (∀ y, MemB D y V → (R (NatIn.clock D).zero.val y ↔ A y)) ∧
      (∀ i : NatIn D, ∀ y, MemB D y V →
        (R ((NatIn.clock D).next i).val y ↔ ∃ x, MemB D x V ∧ R i.val x ∧ F x y)) := by
  obtain ⟨U, codes⟩ := graphCodeBound h (NatIn.omegaSet D) V
  let R : D → D → Prop := fun i y =>
    ∀ g, MemB D g U → Closed V A F (entry h g) → entry h g i y
  have bd : BDefRel (MemB D) R := by
    unfold BDefRel
    apply bdef_congr (bdef_all (.constant U)
      (bdef_imp (bdef_subst (closedDef V A F ha hf h) ![.var 2])
        (entryDef h (.var 2) (.var 0) (.var 1))))
    intro v
    rfl
  have cl : Closed V A F R := by
    constructor
    · exact fun y hy ay g _ cg => cg.1 y hy ay
    · intro i hi k hk s x hx y hy rx e g hg cg
      exact cg.2 i hi k hk s x hx y hy (rx g hg cg) e
  have least (P : D → D → Prop) (dp : BDefRel (MemB D) P) (cp : Closed V A F P)
      (i : NatIn D) (y : D) (hy : MemB D y V) (ry : R i.val y) : P i.val y := by
    obtain ⟨g, hg, eq⟩ := codes P dp
    apply (eq _ _ (NatIn.mem i) hy).1
    apply ry g hg
    constructor
    · intro x hx ax
      exact (eq _ _ (NatIn.mem (NatIn.clock D).zero) hx).2 (cp.1 x hx ax)
    · intro a ha' b hb s x hx z hz gx e
      exact (eq _ _ hb hz).2 (cp.2 a ha' b hb s x hx z hz ((eq _ _ ha' hx).1 gx) e)
  have inv : Closed V A F (extendOnce V A F R) := by
    constructor
    · exact fun y _ ay => .inl ⟨rfl, ay⟩
    · intro i hi k hk s x hx y hy ext e
      refine .inr ⟨i, hi, s, x, hx, ?_, e⟩
      rcases ext with ⟨eq, ax⟩ | ⟨a, ha', t, z, hz, rz, f⟩
      · rw [eq]
        exact cl.1 _ hx ax
      · exact cl.2 a ha' i hi t z hz x hx rz f
  have back := least _ (extendDef V A F ha hf bd) inv
  refine ⟨R, bd, ?_, ?_⟩
  · intro y hy
    refine ⟨fun ry => ?_, cl.1 _ hy⟩
    rcases back (NatIn.clock D).zero y hy ry with e | ⟨i, _, s, _⟩
    · exact e.2
    · exact False.elim (NatIn.zero i ((s i).2 (Or.inr rfl)))
  · intro i y hy
    constructor
    · intro ry
      rcases back ((NatIn.clock D).next i) y hy ry with e | ⟨k, hk, s, u⟩
      · exact False.elim (next_ne_zero i e.1)
      · let p : NatIn D := ⟨k, (NatIn.mem_omega k).1 hk⟩
        have eq : (NatIn.clock D).next p = (NatIn.clock D).next i := (NatIn.succ_eq (i := p) (k := (NatIn.clock D).next i)).mp s
        have kv : k = i.val := congrArg Subtype.val (NatIn.next_injective D eq)
        rw [kv] at u
        exact u
    · rintro ⟨x, hx, rx, e⟩
      exact cl.2 _ (NatIn.mem i) _ (NatIn.mem _) (NatIn.successor i) _ hx _ hy rx e

namespace Iteration
variable {D : BM} {n : ℕ}

/-- Transport of pure bounded formulas is transport of their constants.
This lemma does not extend the separation language by the automorphism. -/
private theorem mapped {φ : Fml D n} (b : Delta0 φ) (f : D → D) :
    Delta0 (φ.mapConsts f) := by
  induction b with
  | bot => exact .bot
  | equal _ _ => exact .equal _ _
  | mem _ _ => exact .mem _ _
  | imp _ _ ih ik => exact .imp ih ik
  | ball a _ ih =>
    have e : (a.rename Fin.castSucc).mapConsts f = (a.mapConsts f).rename Fin.castSucc := by
      cases a <;> rfl
    simp only [Fml.mapConsts, e]
    exact .ball (a.mapConsts f) ih

theorem pullback (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)
    {R : D → D → Prop} (br : BDefRel (MemB D) R) :
    BDefRel (MemB D) (fun i y => R (j i) (j y)) := by
  obtain ⟨φ, dφ, hφ⟩ := br
  refine ⟨φ.mapConsts j.symm, mapped dφ _, ?_⟩
  intro v
  rw [Fml.eval_mapConsts]
  have hj' (x y : D) : MemB D (j.symm x) (j.symm y) ↔ MemB D x y := by
    simpa using (hj (j.symm x) (j.symm y)).symm
  have hv : j.symm ∘ (j ∘ v) = v := by funext i; simp
  have key := (eval_auto j.symm hj' φ (j ∘ v)).trans (hφ _)
  rw [hv] at key
  exact key

def contents (D : BM) (y : D) : Set D := {z | MemB D z y}

theorem contents_inj (h : BaseProperties (MemB D)) : Function.Injective (contents D) := by
  intro x y e
  exact h.ext x y (fun z => Set.ext_iff.mp e z)

theorem seedDef (h : BaseProperties (MemB D)) (X : Set D) :
    BDef (MemB D) (fun v : Fin 1 → D => X = contents D (v 0)) := by
  by_cases rep : ∃ x, X = contents D x
  · obtain ⟨x, rfl⟩ := rep
    exact bdef_congr (bdef_eq (.constant x) (.var 0))
      (fun _ => (contents_inj h).eq_iff.symm)
  · apply bdef_congr (bdef_not (bdef_eq (.var 0) (.var 0)))
    intro v
    exact ⟨fun bad => (bad rfl).elim, fun e => (rep ⟨v 0, e⟩).elim⟩

theorem contents_image (j : D ≃ D)
    (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y) (x : D) :
    j '' contents D x = contents D (j x) := by
  ext y
  obtain ⟨z, rfl⟩ := j.surjective y
  exact ⟨fun ⟨u, hu, e⟩ => (hj z x).2 (j.injective e ▸ hu),
    fun hy => ⟨z, (hj z x).1 hy, rfl⟩⟩

theorem injective_image (j : D ≃ D) : Function.Injective (fun X : Set D => j '' X) := by
  intro X Y e
  ext x
  have inImage (S : Set D) : x ∈ S ↔ j x ∈ j '' S := by
    exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨u, hu, he⟩ => j.injective he ▸ hu⟩
  exact (inImage X).trans ((Set.ext_iff.mp e _).trans (inImage Y).symm)

/-- Data extracted from the bounded graph and iteration theorems. -/
structure Family (D : BM) (h : BaseProperties (MemB D)) (r V : D) where
  domain : ∀ X Y, powerEdge h r X Y →
    ∃ x y, MemB D x V ∧ MemB D y V ∧ X = contents D x ∧ Y = contents D y
  R : Set D → D → D → Prop
  bd : ∀ X, BDefRel (MemB D) (R X)
  base : ∀ X y, MemB D y V → (R X (NatIn.clock D).zero.val y ↔ X = contents D y)
  step : ∀ X (i : NatIn D) y, MemB D y V →
    (R X ((NatIn.clock D).next i).val y ↔
      ∃ x, MemB D x V ∧ R X i.val x ∧ powerEdge h r (contents D x) (contents D y))

namespace Family

variable {h : BaseProperties (MemB D)} {r V : D} (S : Family D h r V)

theorem unique (X : Set D) (i : NatIn D) :
    ∀ x, MemB D x V → ∀ y, MemB D y V → S.R X i.val x → S.R X i.val y → x = y := by
  let P : D → Prop := fun k => ∀ x, MemB D x V → ∀ y, MemB D y V →
    S.R X k x → S.R X k y → x = y
  have bd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_all (.constant V) (bdef_all (.constant V)
      (bdef_imp (bdef_rel_apply (S.bd X) (.var 0) (.var 1))
        (bdef_imp (bdef_rel_apply (S.bd X) (.var 0) (.var 2))
          (bdef_eq (.var 1) (.var 2))))))
    intro v
    rfl
  refine NatIn.inductionOn P bd ?_ ?_ i
  · intro x hx y hy rx ry
    exact contents_inj h (((S.base X x hx).mp rx).symm.trans ((S.base X y hy).mp ry))
  · intro k ih x hx y hy rx ry
    obtain ⟨u, hu, ru, ex⟩ := (S.step X k _ hx).mp rx
    obtain ⟨v, hv, rv, ey⟩ := (S.step X k _ hy).mp ry
    have e : u = v := ih u hu v hv ru rv
    rw [e] at ex
    exact contents_inj h (powerEdge_functional h ex ey)

variable (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)
  (hr : j r = r) (hv : j V = V)

include hr hv in
theorem move (X : Set D) (i : NatIn D) (y : D) (hy : MemB D y V) :
    S.R (j '' X) ((NatIn.shift D j hj).act i).val (j y) ↔ S.R X i.val y := by
  let P : D → Prop := fun k =>
    ∀ z, MemB D z V → (S.R (j '' X) (j k) (j z) ↔ S.R X k z)
  have bd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_all (.constant V)
      (bdef_iff (bdef_rel_apply (pullback j hj (S.bd (j '' X))) (.var 0) (.var 1))
        (bdef_rel_apply (S.bd X) (.var 0) (.var 1))))
    intro v
    rfl
  have mem (x : D) : MemB D (j x) V ↔ MemB D x V := by
    have t := hj x V
    rw [hv] at t
    exact t
  have edge (x z : D) :
      powerEdge h r (contents D (j x)) (contents D (j z)) ↔
        powerEdge h r (contents D x) (contents D z) := by
    rw [← contents_image j hj x, ← contents_image j hj z]
    exact powerEdge_auto h j hj hr _ _
  have allP (k : NatIn D) : P k.val := by
    refine NatIn.inductionOn P bd ?_ ?_ k
    · intro z hz
      rw [← NatIn.action j hj, (NatIn.shift D j hj).zero,
        S.base _ _ ((mem z).2 hz), S.base _ _ hz, ← contents_image j hj z]
      exact (injective_image j).eq_iff
    · intro l ih z hz
      rw [← NatIn.action j hj, (NatIn.shift D j hj).next,
        S.step _ _ _ ((mem z).2 hz), S.step _ _ _ hz, NatIn.action j hj]
      constructor
      · rintro ⟨w, hw, rw', e⟩
        obtain ⟨x, rfl⟩ := j.surjective w
        have hx := (mem x).1 hw
        exact ⟨x, hx, (ih x hx).1 rw', (edge x z).1 e⟩
      · rintro ⟨x, hx, rx, e⟩
        exact ⟨j x, (mem x).2 hx, (ih x hx).2 rx, (edge x z).2 e⟩
  rw [NatIn.action j hj]
  exact allP i y hy

/-- At time zero even an external set can be an argument of the run.
Every positive endpoint is represented in V, since edges have both ends in V. -/
noncomputable def run (X : Set D) (i : NatIn D) : Option (Set D) := by
  classical
  exact if i = (NatIn.clock D).zero then some X
    else if e : ∃ x, MemB D x V ∧ S.R X i.val x then some (contents D e.choose)
    else none

theorem start (X : Set D) : S.run X (NatIn.clock D).zero = some X := by
  simp [run]

theorem endpoint (X : Set D) (i : NatIn D) (x : D) (hx : MemB D x V) :
    S.run X i = some (contents D x) ↔ S.R X i.val x := by
  classical
  by_cases e : i = (NatIn.clock D).zero
  · rw [e, S.start, S.base X x hx, Option.some.injEq]
  · unfold run
    rw [if_neg e]
    by_cases p : ∃ y, MemB D y V ∧ S.R X i.val y
    · rw [dif_pos p, Option.some.injEq]
      constructor
      · intro eq
        have eq' := contents_inj h eq
        exact eq' ▸ p.choose_spec.2
      · intro rx
        exact congrArg (contents D) (S.unique X i _ p.choose_spec.1 x hx p.choose_spec.2 rx)
    · rw [dif_neg p]
      exact ⟨fun hn => (by cases hn), fun rx => (p ⟨x, hx, rx⟩).elim⟩

theorem coded (X : Set D) (i : NatIn D)
    (cond : i = (NatIn.clock D).zero → ∃ x, MemB D x V ∧ X = contents D x)
    (Z : Set D) (hz : S.run X i = some Z) :
    ∃ x, MemB D x V ∧ Z = contents D x := by
  classical
  by_cases e : i = (NatIn.clock D).zero
  · rw [e, S.start, Option.some.injEq] at hz
    rw [← hz]
    exact cond e
  unfold run at hz
  rw [if_neg e] at hz
  by_cases p : ∃ y, MemB D y V ∧ S.R X i.val y
  · rw [dif_pos p, Option.some.injEq] at hz
    exact ⟨_, p.choose_spec.1, hz.symm⟩
  · rw [dif_neg p] at hz
    cases hz

theorem nextCoded (X : Set D) (i : NatIn D) (Z : Set D)
    (hz : S.run X ((NatIn.clock D).next i) = some Z) :
    ∃ x, MemB D x V ∧ Z = contents D x :=
  S.coded X _ (fun e => False.elim (next_ne_zero i (congrArg Subtype.val e))) Z hz

theorem follows (X : Set D) (i : NatIn D) (Z : Set D) :
    S.run X ((NatIn.clock D).next i) = some Z ↔
      ∃ Y, S.run X i = some Y ∧ powerEdge h r Y Z := by
  constructor
  · intro hz
    obtain ⟨z, hz', rfl⟩ := S.nextCoded X i Z hz
    obtain ⟨y, hy, ry, e⟩ := (S.step X i z hz').1 ((S.endpoint _ _ z hz').1 hz)
    exact ⟨contents D y, (S.endpoint _ _ y hy).2 ry, e⟩
  · rintro ⟨Y, hy, edge⟩
    obtain ⟨y, z, my, mz, rfl, rfl⟩ := S.domain _ _ edge
    exact (S.endpoint _ _ z mz).2 ((S.step X i z mz).2
      ⟨y, my, (S.endpoint _ _ y my).1 hy, edge⟩)

include hr hv in
theorem shifted (X : Set D) (i : NatIn D) :
    S.run (j '' X) ((NatIn.shift D j hj).act i) = (S.run X i).map (fun Z => j '' Z) := by
  by_cases z : i = (NatIn.clock D).zero
  · rw [z, (NatIn.shift D j hj).zero, S.start, S.start]
    rfl
  have nz : (NatIn.shift D j hj).act i ≠ (NatIn.clock D).zero := by
    intro e
    obtain ⟨u, hu⟩ := (NatIn.clock D).pred i z
    rw [← hu, (NatIn.shift D j hj).next] at e
    exact next_ne_zero _ (congrArg Subtype.val e)
  have eq (x : D) (hx : MemB D x V) :
      S.run (j '' X) ((NatIn.shift D j hj).act i) = some (contents D (j x)) ↔
        S.run X i = some (contents D x) := by
    have hmem := (hj x V).2 hx
    rw [hv] at hmem
    rw [S.endpoint _ _ _ hmem, S.endpoint _ _ _ hx]
    exact S.move j hj hr hv X i x hx
  cases e : S.run X i with
  | some Z =>
    obtain ⟨x, hx, rfl⟩ := S.coded X i (fun hi => (z hi).elim) Z e
    change _ = some (j '' contents D x)
    rw [contents_image j hj]
    exact (eq x hx).2 e
  | none =>
    cases p : S.run (j '' X) ((NatIn.shift D j hj).act i) with
    | none => rfl
    | some Z =>
      obtain ⟨y, hy, rfl⟩ := S.coded _ _ (fun hi => (nz hi).elim) Z p
      obtain ⟨x, rfl⟩ := j.surjective y
      have hx := (hj x V).1 (hv.symm ▸ hy)
      have bad := (eq x hx).1 p
      rw [e] at bad
      cases bad

theorem leastFailure (X : Set D) (bad : ∃ i, S.run X i = none) :
    ∃ i, First (fun k => S.run X k = none) i := by
  let P : D → Prop := fun i => i ≠ (NatIn.clock D).zero.val ∧
    ∀ x, MemB D x V → ¬ S.R X i x
  have bd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_and
      (bdef_not (bdef_eq (.var 0) (.constant (NatIn.clock D).zero.val)))
      (bdef_all (.constant V) (bdef_not (bdef_rel_apply (S.bd X) (.var 0) (.var 1)))))
    intro v
    rfl
  have eq (i : NatIn D) : S.run X i = none ↔ P i.val := by
    constructor
    · intro e
      constructor
      · intro eq
        have h0 : i = (NatIn.clock D).zero := Subtype.ext eq
        rw [h0, S.start] at e
        cases e
      · intro x hx rx
        rw [(S.endpoint _ _ _ hx).2 rx] at e
        cases e
    · intro p
      cases e : S.run X i with
      | none => rfl
      | some Z =>
        obtain ⟨x, hx, rfl⟩ := S.coded X i
          (fun eq => (p.1 (congrArg Subtype.val eq)).elim) Z e
        exact False.elim (p.2 x hx ((S.endpoint _ _ _ hx).1 e))
  obtain ⟨k, hk⟩ := bad
  obtain ⟨i, hi, first⟩ := NatIn.minimum P bd ⟨k, (eq k).1 hk⟩
  exact ⟨i, (eq i).2 hi, fun m hm => first m ((eq m).1 hm)⟩

theorem leastMismatch (X Y : Set D)
    (bad : ∃ i, S.run X ((NatIn.clock D).next i) ≠ S.run Y i) :
    ∃ i, First (fun k => S.run X ((NatIn.clock D).next k) ≠ S.run Y k) i := by
  classical
  by_cases represented : ∃ y, MemB D y V ∧ Y = contents D y
  · let P : D → Prop := fun i =>
      ¬ ∀ k, MemB D k (NatIn.omegaSet D) → Successor (MemB D) i k →
        ∀ y, MemB D y V → (S.R X k y ↔ S.R Y i y)
    have bd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
      apply bdef_congr (bdef_not (bdef_all (.constant (NatIn.omegaSet D))
        (bdef_imp (bdef_rel_apply (NatIn.bdef_successor D) (.var 0) (.var 1))
          (bdef_all (.constant V)
            (bdef_iff (bdef_rel_apply (S.bd X) (.var 1) (.var 2))
              (bdef_rel_apply (S.bd Y) (.var 0) (.var 2)))))))
      intro v
      rfl
    have eq (i : NatIn D) :
        S.run X ((NatIn.clock D).next i) ≠ S.run Y i ↔ P i.val := by
      apply not_congr
      constructor
      · intro e k hk s y hy
        let l : NatIn D := ⟨k, (NatIn.mem_omega k).1 hk⟩
        have el : (NatIn.clock D).next i = l := (NatIn.succ_eq (i := i) (k := l)).mp s
        have ek : k = ((NatIn.clock D).next i).val := congrArg Subtype.val el.symm
        rw [ek, ← S.endpoint _ _ _ hy, ← S.endpoint _ _ _ hy, e]
      · intro same
        have both (y : D) (hy : MemB D y V) :
            S.run X ((NatIn.clock D).next i) = some (contents D y) ↔
              S.run Y i = some (contents D y) := by
          rw [S.endpoint _ _ _ hy, S.endpoint _ _ _ hy]
          exact same _ (NatIn.mem _) (NatIn.successor i) y hy
        cases l : S.run X ((NatIn.clock D).next i) with
        | some Z =>
          obtain ⟨y, hy, rfl⟩ := S.nextCoded X i _ l
          exact ((both y hy).1 l).symm
        | none =>
          cases t : S.run Y i with
          | none => rfl
          | some Z =>
            obtain ⟨y, hy, rfl⟩ := S.coded Y i (fun _ => represented) _ t
            exact l.symm.trans ((both y hy).2 t)
    obtain ⟨k, hk⟩ := bad
    obtain ⟨i, hi, first⟩ := NatIn.minimum P bd ⟨k, (eq k).1 hk⟩
    exact ⟨i, (eq i).2 hi, fun m hm => first m ((eq m).1 hm)⟩
  · refine ⟨(NatIn.clock D).zero, ?_, fun i _ => NatIn.zero_le i⟩
    intro e
    rw [S.start Y] at e
    exact represented (S.nextCoded _ _ _ e)

end Family
end Iteration

open Iteration in
/-- The paths needed by the four-colour obstruction. On the source of
any edge their endpoint relation is bounded, with all values represented
in the same internal set V. -/
theorem internalPaths (D : BM) (h : BaseProperties (MemB D)) (j : D ≃ D)
    (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y) {r : D} (hr : j r = r) :
    ∃ P : Paths (NatIn.shift D j hj) (fun X : Set D => j '' X) (powerEdge h r),
      ∃ V : D, ∀ X Y : Set D, powerEdge h r X Y →
        ∃ R : D → D → Prop, BDefRel (MemB D) R ∧
          (∀ i : NatIn D, ∀ x : D, R i.val x ↔
            MemB D x V ∧ P.run X i = some {z | MemB D z x}) ∧
          (∀ i : NatIn D, ∀ Z, P.run X i = some Z →
            ∃ x, MemB D x V ∧ Z = {z | MemB D z x}) := by
  classical
  obtain ⟨V, hv, dom, bd⟩ := powerGraph h j hj hr
  let F := fun x y => MemB D x V ∧ MemB D y V ∧
    powerEdge h r (contents D x) (contents D y)
  choose R br base step using fun X : Set D =>
    internalIteration D h V (fun x => X = contents D x) F (seedDef h X) bd
  let S : Family D h r V := {
    domain := dom
    R := R
    bd := br
    base := base
    step := by
      intro X i y hy
      rw [step X i y hy]
      constructor
      · rintro ⟨x, hx, rx, _, _, edge⟩
        exact ⟨x, hx, rx, edge⟩
      · rintro ⟨x, hx, rx, edge⟩
        exact ⟨x, hx, rx, hx, hy, edge⟩
  }
  let P : Paths (NatIn.shift D j hj) (fun X : Set D => j '' X) (powerEdge h r) := {
    run := S.run
    start := S.start
    step := S.follows
    transport := S.shifted j hj hr hv
    leastFailure := S.leastFailure
    leastMismatch := S.leastMismatch
  }
  refine ⟨P, V, ?_⟩
  intro X Y edge
  obtain ⟨x, _, hx, _, ex, _⟩ := S.domain _ _ edge
  refine ⟨fun i y => MemB D y V ∧ S.R X i y, ?_, ?_, ?_⟩
  · exact bdef_and (bdef_mem (.var 1) (.constant V)) (S.bd X)
  · intro i y
    exact and_congr_right fun hy => (S.endpoint X i y hy).symm
  · intro i Z hz
    exact S.coded X i (fun _ => ⟨x, hx, ex⟩) Z hz

end BoffaF.Obstruction
