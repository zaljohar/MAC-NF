import BoffaF.Naturals

/-!
# Arithmetic operations on a model's natural numbers

We construct the least inductive graph as the intersection of all closed
graphs in a fixed set. Removing one pair from that intersection proves the
inversion rule. Existence and uniqueness then follow by *internal* bounded
induction. The graph bound is independent of both inputs.
-/

noncomputable section
namespace BoffaF.Obstruction.PA

open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.CoherentTagged
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open NatIn

variable {D : BM}

def BD3 (R : D → D → D → Prop) : Prop :=
  BDef (MemB D) (fun v : Fin 3 → D => R (v 0) (v 1) (v 2))

theorem apply3 {R : D → D → D → Prop} (hr : BD3 R) {n : ℕ}
    (a b c : Atom D n) :
    BDef (MemB D) (fun v => R (a.eval id v) (b.eval id v) (c.eval id v)) :=
  bdef_subst (n := 3) hr ![a,b,c]

theorem next_ne_zero (i : NatIn D) : (clock D).next i ≠ (clock D).zero :=
  ne_of_gt (lt_of_le_of_lt (NatIn.zero_le i) ((clock D).advance i))

/-- A parameterized starting value and a unary iteration step depending on
the same parameter. Both graphs have bounded definitions with parameters. -/
structure Rule (D : BM) where
  start : NatIn D → NatIn D
  step : NatIn D → NatIn D → NatIn D
  initR : D → D → Prop
  stepR : D → D → D → Prop
  initBD : BDefRel (MemB D) initR
  stepBD : BD3 stepR
  initOK : ∀ x z : NatIn D, initR x.val z.val ↔ start x = z
  stepOK : ∀ x y z : NatIn D, stepR x.val y.val z.val ↔ step x y = z

namespace Rule

theorem baseFacts (D : BM) : BaseProperties (MemB D) := by
  obtain ⟨h, _⟩ := model_shift D
  exact h

private def pw (a : D) : D := Classical.choose ((baseFacts D).power a)

private theorem pw_iff (a z : D) : MemB D z (pw a) ↔ Included (MemB D) z a :=
  Classical.choose_spec ((baseFacts D).power a) z

private def pairs (D : BM) : D := pw (pw (omegaSet D))

def entry (i y g : D) : Prop :=
  MemB D (ordered (baseFacts D).pair i y) g

private theorem entryBD (D : BM) : BD3 (D := D) entry := by
  unfold BD3
  apply bdef_congr (bdef_ex (.var 2) (bdef_ordered (baseFacts D).pair
    (baseFacts D).ext (.var 0) (.var 1) (.var 3)))
  intro v
  constructor
  · rintro ⟨t, ht, he⟩
    change ordered (baseFacts D).pair (v 0) (v 1) = t at he
    subst he
    exact ht
  · exact fun h => ⟨_, h, rfl⟩

private theorem pair_mem_bound (i y : NatIn D) :
    MemB D (ordered (baseFacts D).pair i.val y.val) (pairs D) := by
  let hp := (baseFacts D).pair
  apply (pw_iff _ _).2
  intro u hu
  apply (pw_iff _ _).2
  intro z hz
  rcases (pair_mem hp (sing hp i.val) (pair hp i.val y.val) u).1 hu with h | h
  · rw [h] at hz
    rw [(sing_mem hp _ _).1 hz]
    exact NatIn.mem i
  · rw [h] at hz
    rcases (pair_mem hp _ _ _).1 hz with h' | h'
    · rw [h']; exact NatIn.mem i
    · rw [h']; exact NatIn.mem y

private theorem collect {R : D → D → Prop} (hd : BDefRel (MemB D) R) :
    ∃ g, MemB D g (pw (pairs D)) ∧
      ∀ i y : NatIn D, entry i.val y.val g ↔ R i.val y.val := by
  obtain ⟨f,hf⟩ := graphCode (baseFacts D) (omegaSet D) (omegaSet D) hd
  obtain ⟨g,hg⟩ := boundedCut (baseFacts D) (pairs D) (fun t => MemB D t f)
    (bdef_mem (.var 0) (.constant f))
  refine ⟨g, (pw_iff _ _).2 (fun t ht => ((hg t).1 ht).1), ?_⟩
  intro i y
  unfold entry
  rw [hg, and_iff_right (pair_mem_bound i y)]
  exact hf _ _ (NatIn.mem i) (NatIn.mem y)

variable (A : Rule D)

private def closed (x g : D) : Prop :=
  (∀ y, MemB D y (omegaSet D) → A.initR x y → entry (clock D).zero.val y g) ∧
  (∀ i, MemB D i (omegaSet D) → ∀ k, MemB D k (omegaSet D) →
    ∀ y, MemB D y (omegaSet D) → ∀ z, MemB D z (omegaSet D) →
      Successor (MemB D) i k → entry i y g → A.stepR x y z → entry k z g)

private theorem closedBD : BDefRel (MemB D) A.closed := by
  unfold BDefRel
  let w := omegaSet D
  apply bdef_congr (bdef_and
    (bdef_all (.constant w) (bdef_imp (bdef_rel_apply A.initBD (.var 0) (.var 2))
      (apply3 (entryBD D) (.constant (clock D).zero.val) (.var 2) (.var 1))))
    (bdef_all (.constant w) (bdef_all (.constant w)
      (bdef_all (.constant w) (bdef_all (.constant w)
        (bdef_imp (bdef_rel_apply (bdef_successor D) (.var 2) (.var 3))
          (bdef_imp (apply3 (entryBD D) (.var 2) (.var 4) (.var 1))
            (bdef_imp (apply3 A.stepBD (.var 0) (.var 4) (.var 5))
              (apply3 (entryBD D) (.var 3) (.var 5) (.var 1))))))))))
  intro v
  rfl

/-- This definition is used also at nonstandard indices. -/
def graph (x i y : D) : Prop :=
  ∀ g, MemB D g (pw (pairs D)) → A.closed x g → entry i y g

theorem graphBD : BD3 A.graph := by
  unfold BD3
  apply bdef_congr (bdef_all (.constant (pw (pairs D)))
    (bdef_imp (bdef_rel_apply A.closedBD (.var 0) (.var 3))
      (apply3 (entryBD D) (.var 1) (.var 2) (.var 3))))
  intro v
  rfl

private theorem graph_start (x : NatIn D) :
    A.graph x.val (clock D).zero.val (A.start x).val := by
  intro g _ hg
  exact hg.1 _ (NatIn.mem _) ((A.initOK x _).2 rfl)

private theorem graph_step (x i y : NatIn D) (h : A.graph x.val i.val y.val) :
    A.graph x.val ((clock D).next i).val (A.step x y).val := by
  intro g hg hc
  exact hc.2 _ (NatIn.mem i) _ (NatIn.mem _) _ (NatIn.mem y) _ (NatIn.mem _)
    (NatIn.successor i) (h g hg hc) ((A.stepOK x y _).2 rfl)

/-- If a graph entry is neither a starting pair nor obtained by a single
step, deleting just that entry leaves a closed graph. -/
private theorem invert (x i y : NatIn D) (h : A.graph x.val i.val y.val) :
    (i = (clock D).zero ∧ y = A.start x) ∨
      ∃ k z : NatIn D, A.graph x.val k.val z.val ∧
        i = (clock D).next k ∧ y = A.step x z := by
  classical
  by_contra bad
  let R : D → D → Prop := fun k z =>
    A.graph x.val k z ∧ ¬ (i.val = k ∧ y.val = z)
  have hd : BDefRel (MemB D) R :=
    bdef_and (apply3 A.graphBD (.constant x.val) (.var 0) (.var 1))
      (bdef_not (bdef_and (bdef_eq (.constant i.val) (.var 0))
        (bdef_eq (.constant y.val) (.var 1))))
  obtain ⟨g,hg,read⟩ := collect hd
  have hc : A.closed x.val g := by
    constructor
    · intro u hu hi
      let a : NatIn D := ⟨u,(mem_omega u).mp hu⟩
      have ha := (A.initOK x a).mp hi
      change entry _ a.val g
      rw [← ha]
      exact (read _ _).2 ⟨A.graph_start x,
        fun e => bad (.inl ⟨Subtype.ext e.1, Subtype.ext e.2⟩)⟩
    · intro k hk l hl u hu v hv hs he ht
      let m : NatIn D := ⟨k,(mem_omega k).mp hk⟩
      let n : NatIn D := ⟨l,(mem_omega l).mp hl⟩
      let a : NatIn D := ⟨u,(mem_omega u).mp hu⟩
      let b : NatIn D := ⟨v,(mem_omega v).mp hv⟩
      have hn : (clock D).next m = n := (NatIn.succ_eq (i := m) (k := n)).mp hs
      have hb := (A.stepOK x a b).mp ht
      have hm := ((read m a).mp he).1
      change entry n.val b.val g
      rw [← hn, ← hb]
      exact (read _ _).2 ⟨A.graph_step x m a hm,
        fun e => bad (.inr ⟨m,a,hm,Subtype.ext e.1,Subtype.ext e.2⟩)⟩
  exact ((read i y).mp (h g hg hc)).2 ⟨rfl,rfl⟩

private def uniqueAt (x i : D) : Prop :=
  ∃ y, MemB D y (omegaSet D) ∧ A.graph x i y ∧
    ∀ z, MemB D z (omegaSet D) → A.graph x i z → z = y

private theorem uniqueBD (x : D) :
    BDef (MemB D) (fun v : Fin 1 → D => A.uniqueAt x (v 0)) := by
  apply bdef_congr (bdef_ex (.constant (omegaSet D))
    (bdef_and (apply3 A.graphBD (.constant x) (.var 0) (.var 1))
      (bdef_all (.constant (omegaSet D))
        (bdef_imp (apply3 A.graphBD (.constant x) (.var 0) (.var 2))
          (bdef_eq (.var 2) (.var 1))))))
  intro v
  rfl

private theorem total (x i : NatIn D) : A.uniqueAt x.val i.val := by
  refine NatIn.inductionOn (A.uniqueAt x.val) (A.uniqueBD x.val) ?_ ?_ i
  · refine ⟨_, NatIn.mem _, A.graph_start x, ?_⟩
    intro z hz ht
    let b : NatIn D := ⟨z,(mem_omega z).mp hz⟩
    rcases A.invert x (clock D).zero b ht with h | ⟨k,_,_,hk,_⟩
    · exact congrArg Subtype.val h.2
    · exact (next_ne_zero k hk.symm).elim
  · rintro k ⟨y,hy,he,hu⟩
    let a : NatIn D := ⟨y,(mem_omega y).mp hy⟩
    refine ⟨_, NatIn.mem _, A.graph_step x k a he, ?_⟩
    intro z hz ht
    let b : NatIn D := ⟨z,(mem_omega z).mp hz⟩
    rcases A.invert x ((clock D).next k) b ht with h | ⟨l,c,hc,hl,hb⟩
    · exact (next_ne_zero k h.1).elim
    · have eq := NatIn.next_injective D hl
      subst l
      have ca : c = a := Subtype.ext (hu _ (NatIn.mem c) hc)
      exact congrArg Subtype.val (hb.trans (congrArg (A.step x) ca))

def run (x i : NatIn D) : NatIn D :=
  ⟨Classical.choose (A.total x i),
    (mem_omega _).mp (Classical.choose_spec (A.total x i)).1⟩

theorem graph_iff (x i y : NatIn D) :
    A.graph x.val i.val y.val ↔ A.run x i = y := by
  have h := Classical.choose_spec (A.total x i)
  constructor
  · exact fun hy => Subtype.ext (h.2.2 _ (NatIn.mem y) hy).symm
  · rintro rfl
    exact h.2.1

theorem run_zero (x : NatIn D) : A.run x (clock D).zero = A.start x :=
  (A.graph_iff _ _ _).mp (A.graph_start x)

theorem run_next (x i : NatIn D) :
    A.run x ((clock D).next i) = A.step x (A.run x i) :=
  (A.graph_iff _ _ _).mp (A.graph_step x i _ ((A.graph_iff x i _).mpr rfl))

end Rule

def addition (D : BM) : Rule D where
  start x := x
  step _ y := (clock D).next y
  initR x y := x = y
  stepR _ y z := Successor (MemB D) y z
  initBD := bdef_eq (.var 0) (.var 1)
  stepBD := bdef_rel_apply (bdef_successor D) (.var 1) (.var 2)
  initOK := fun _ _ => ⟨Subtype.ext, congrArg Subtype.val⟩
  stepOK := fun _ _ _ => NatIn.succ_eq

def multiplication (D : BM) : Rule D where
  start _ := (clock D).zero
  step x y := (addition D).run y x
  initR _ y := (clock D).zero.val = y
  stepR x y z := (addition D).graph y x z
  initBD := bdef_eq (.constant (clock D).zero.val) (.var 1)
  stepBD := apply3 (addition D).graphBD (.var 1) (.var 0) (.var 2)
  initOK := fun _ _ => ⟨Subtype.ext, congrArg Subtype.val⟩
  stepOK := fun x y z => (addition D).graph_iff y x z

end BoffaF.Obstruction.PA
end

noncomputable section
namespace BoffaF.Obstruction.PA.Rule

open StrictHomogeneity StrictHomogeneity.DefinableMaps NatIn
variable {D : BM} (A : Rule D)

private theorem closed_iff (x : NatIn D) (g : D) :
    A.closed x.val g ↔
      entry (clock D).zero.val (A.start x).val g ∧
      ∀ i y : NatIn D, entry i.val y.val g →
        entry ((clock D).next i).val (A.step x y).val g := by
  constructor
  · intro h
    exact ⟨h.1 _ (NatIn.mem _) ((A.initOK x _).2 rfl), fun i y hy =>
      h.2 _ (NatIn.mem i) _ (NatIn.mem _) _ (NatIn.mem y) _ (NatIn.mem _)
        (NatIn.successor i) hy ((A.stepOK x y _).2 rfl)⟩
  · rintro ⟨hz,hs⟩
    constructor
    · intro y hy ht
      let a : NatIn D := ⟨y,(mem_omega y).mp hy⟩
      change entry _ a.val g
      rw [← (A.initOK x a).mp ht]
      exact hz
    · intro k hk l hl u hu v hv hnext he ht
      let m : NatIn D := ⟨k,(mem_omega k).mp hk⟩
      let n : NatIn D := ⟨l,(mem_omega l).mp hl⟩
      let a : NatIn D := ⟨u,(mem_omega u).mp hu⟩
      let b : NatIn D := ⟨v,(mem_omega v).mp hv⟩
      change entry n.val b.val g
      rw [← (NatIn.succ_eq (i := m) (k := n)).mp hnext, ← (A.stepOK x a b).mp ht]
      exact hs m a he

variable (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)

include hj
private theorem maps_pw (a : D) (ha : j a = a) : j (pw a) = pw a := by
  apply (baseFacts D).ext
  intro y
  obtain ⟨u,rfl⟩ := j.surjective y
  rw [hj,pw_iff,pw_iff]
  constructor
  · intro h z hz
    obtain ⟨v,rfl⟩ := j.surjective z
    have hv := (hj v a).mpr (h v ((hj _ _).mp hz))
    rwa [ha] at hv
  · intro h z hz
    apply (hj z a).mp
    rw [ha]
    exact h _ ((hj _ _).mpr hz)

private theorem maps_bound : j (pw (pairs D)) = pw (pairs D) := by
  apply maps_pw j hj
  apply maps_pw j hj
  apply maps_pw j hj
  apply (baseFacts D).ext
  intro y
  obtain ⟨x,rfl⟩ := j.surjective y
  rw [hj,mem_omega,mem_omega]
  exact (holdsAt_auto D j hj numberFormula x).symm

private theorem maps_entry (i y : NatIn D) (g : D) :
    entry ((shift D j hj).act i).val ((shift D j hj).act y).val (j g) ↔
      entry i.val y.val g := by
  let h := baseFacts D
  have pair_map (a b : D) : pair h.pair (j a) (j b) = j (pair h.pair a b) := by
    apply h.ext
    intro t
    obtain ⟨z,rfl⟩ := j.surjective t
    rw [pair_mem h.pair, hj, pair_mem h.pair]
    exact or_congr j.injective.eq_iff j.injective.eq_iff
  unfold entry ordered sing
  rw [NatIn.action, NatIn.action, pair_map i.val i.val, pair_map i.val y.val,
    pair_map, hj]

theorem run_map
    (start : ∀ x, (shift D j hj).act (A.start x) = A.start ((shift D j hj).act x))
    (step : ∀ x y, (shift D j hj).act (A.step x y) =
      A.step ((shift D j hj).act x) ((shift D j hj).act y))
    (x i : NatIn D) : (shift D j hj).act (A.run x i) =
      A.run ((shift D j hj).act x) ((shift D j hj).act i) := by
  let J := shift D j hj
  symm
  apply (A.graph_iff _ _ _).mp
  intro f hf hc
  obtain ⟨g,rfl⟩ := j.surjective f
  have hg : MemB D g (pw (pairs D)) := by
    apply (hj _ _).mp
    rw [maps_bound j hj]
    exact hf
  obtain ⟨hz,hs⟩ := (A.closed_iff (J.act x) _).mp hc
  apply (maps_entry j hj i (A.run x i) g).mpr
  apply ((A.graph_iff x i _).mpr rfl) g hg
  apply (A.closed_iff x g).mpr
  constructor
  · apply (maps_entry j hj _ _ _).mp
    rw [(shift D j hj).zero, start]
    exact hz
  · intro k y he
    apply (maps_entry j hj _ _ _).mp
    rw [(shift D j hj).next, step]
    exact hs _ _ ((maps_entry j hj k y g).mpr he)

end BoffaF.Obstruction.PA.Rule
end

namespace BoffaF.Obstruction.PA.Rule
open NatIn StrictHomogeneity StrictHomogeneity.BoundedBoffa
variable {D : BM}

theorem eval_all_graphs (A : Rule D) (x i y : NatIn D) :
    (∀ g : D,
      (entry (clock D).zero.val (A.start x).val g ∧
        ∀ k z : NatIn D, entry k.val z.val g →
          entry ((clock D).next k).val (A.step x z).val g) →
      entry i.val y.val g) ↔ A.run x i = y := by
  rw [← A.graph_iff]
  constructor
  · exact fun h g _ hg => h g ((A.closed_iff x g).mp hg)
  · intro h g hg
    have hd : BDefRel (MemB D) (fun k z => entry k z g) :=
      apply3 (entryBD D) (.var 0) (.var 1) (.constant g)
    obtain ⟨f,hf,hr⟩ := collect hd
    exact (hr i y).mp (h f hf ((A.closed_iff x f).mpr
      ⟨(hr _ _).mpr hg.1, fun k z he => (hr _ _).mpr (hg.2 k z ((hr k z).mp he))⟩))

end BoffaF.Obstruction.PA.Rule
