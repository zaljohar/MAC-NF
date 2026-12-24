import BoffaF.Trace
import BoffaF.Paths

/-!
# The comparison theorem for the original source theory

Each model has an internally definable chain of cardinal classes, closed
under the power edge at *every* index of its omega. Every bounded test of
these classes with the stated automorphism symmetry agrees at two successive
classes on any specified internally finite initial segment of columns.
-/

namespace BoffaF.Obstruction

open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.DefinableMaps
open StrictHomogeneity.BoundedBoffa
open NatIn Iteration

/-- The range may have nonstandard length. Only the defining relation for
the graph of v needs to be bounded. Nothing here identifies j with a set. -/
structure Chain (D : BM) where
  base : BaseProperties (MemB D)
  j : D ≃ D
  action : (⇑j) = ExactFO.shift (C := Empty) D
  auto : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y
  a : D
  r : D
  rank : RankOf (MemB D) a r
  fixed : j r = r
  inhabited : ∃ z, MemB D z a
  V : D
  v : NatIn D → D
  R : D → D → Prop
  bounded : BDefRel (MemB D) R
  within : ∀ i, MemB D (v i) V
  graph : ∀ (i : NatIn D) x, R i.val x ↔ v i = x
  start : contents D (v (clock D).zero) = cardAt base r a
  step : ∀ i, powerEdge base r (contents D (v i)) (contents D (v ((clock D).next i)))
  move : ∀ i, v ((clock D).next ((NatIn.shift D j auto).act i)) = j (v i)

theorem chain_exists (D : BM) : Nonempty (Chain D) := by
  classical
  obtain ⟨h,j,hj0,hj,hs⟩ := model_shift D
  obtain ⟨a,p,r,ha,hr,hne,hp,he⟩ := fixed_bound h j hj hs
  let X := cardAt h r a
  let g : Set D → Set D := fun Z => j '' Z
  have e : powerEdge h r X (g X) := first_edge h j hj a p r ha hr hp he
  obtain ⟨P,V,get⟩ := internalPaths D h j hj hr
  obtain ⟨R,dR,hR,rep⟩ := get X (g X) e
  let O := P.orbit X e
  have endpoints (i : NatIn D) : ∃ x, MemB D x V ∧ O.path i = some (contents D x) := by
    obtain ⟨Z,hz⟩ := all_lengths O i
    obtain ⟨x,hx,eq⟩ := rep i Z hz
    exact ⟨x,hx,by rw [hz,eq]; rfl⟩
  choose v hv path using endpoints
  refine ⟨⟨h,j,hj0,hj,a,r,ha,hr,hne,V,v,R,dR,hv,?_,?_,?_,?_⟩⟩
  · intro i x
    rw [hR]
    constructor
    · rintro ⟨_,hx⟩
      exact contents_inj h (Option.some.inj ((path i).symm.trans hx))
    · rintro rfl
      exact ⟨hv i,path i⟩
  · exact Option.some.inj ((path _).symm.trans O.start)
  · exact fun i => O.follows i _ _ (path i) (path _)
  · intro i
    apply contents_inj h
    rw [← contents_image j hj]
    apply Option.some.inj
    rw [← path, O.moves, path i]
    rfl

namespace Chain
variable {D : BM} (c : Chain D)

noncomputable abbrev J := NatIn.shift D c.j c.auto

def classes (i : NatIn D) := contents D (c.v i)

theorem start_nonempty : ∀ x ∈ c.classes (clock D).zero, ∃ z, MemB D z x := by
  intro x hx
  unfold classes at hx
  rw [c.start] at hx
  obtain ⟨z,hz⟩ := c.inhabited
  obtain ⟨_,hg⟩ := hx.2
  obtain ⟨u,⟨hu,_⟩,_⟩ := hg.2 z hz
  exact ⟨u,hu⟩

/-- Pull a bounded test on vertex codes back along the *internal* graph.
An arbitrary external sequence of such codes would not suffice. -/
theorem pull_test (Q : D → D → Prop) (dQ : BDefRel (MemB D) Q) :
    ∃ A : D → D → Prop, BDefRel (MemB D) A ∧
      ∀ (i : NatIn D) k, A i.val k ↔ Q (c.v i) k := by
  let A (i k : D) := ∃ x, MemB D x c.V ∧ c.R i x ∧ Q x k
  refine ⟨A,?_,?_⟩
  · unfold BDefRel
    apply bdef_congr (bdef_ex (.constant c.V)
      (bdef_and (bdef_rel_apply c.bounded (.var 0) (.var 2))
        (bdef_rel_apply dQ (.var 2) (.var 1))))
    intro _
    rfl
  · intro i k
    constructor
    · rintro ⟨x,_,hr,hq⟩
      rw [(c.graph i x).1 hr]
      exact hq
    · exact fun hq => ⟨_,c.within i,(c.graph i _).2 rfl,hq⟩

/-- A stronger conclusion than adjacent agreement. Every bounded
initial segment of the test eventually has a constant truth vector. -/
theorem agreement (Q : D → D → Prop) (dQ : BDefRel (MemB D) Q)
    (symm : ∀ x k, Q (c.j x) (c.j k) ↔ Q x k) (n : NatIn D) :
    ∃ t : NatIn D, ∀ i : NatIn D, t ≤ i → ∀ k : NatIn D, k < n →
      (Q (c.v i) k.val ↔ Q (c.v t) k.val) := by
  obtain ⟨A,da,hA⟩ := c.pull_test Q dQ
  have eq : Trace.Equivariant A c.J := by
    intro i k
    rw [hA,hA]
    unfold J
    rw [c.move, NatIn.action]
    exact symm _ _
  obtain ⟨t,ht⟩ := Trace.stabilization A da c.J eq n
  exact ⟨t,fun i hi k hk => (hA i k.val).symm.trans
    ((ht i hi k hk).trans (hA t k.val))⟩

theorem adjacent (Q : D → D → Prop) (dQ : BDefRel (MemB D) Q)
    (symm : ∀ x k, Q (c.j x) (c.j k) ↔ Q x k) (n : NatIn D) :
    ∃ i : NatIn D, ∀ k : NatIn D, k < n →
      (Q (c.v i) k.val ↔ Q (c.v ((clock D).next i)) k.val) := by
  obtain ⟨t,ht⟩ := c.agreement Q dQ symm n
  exact ⟨t,fun k hk => (ht _ (le_of_lt ((clock D).advance t)) k hk).symm⟩

/-- For a table stored as a set of ordered pairs, both the bounded
definition and the symmetry follow from the one equation j G = G. -/
theorem stored (G : D) (fixed : c.j G = G) (n : NatIn D) :
    ∃ i : NatIn D, ∀ k : NatIn D, k < n →
      (entry c.base G (c.v i) k.val ↔
        entry c.base G (c.v ((clock D).next i)) k.val) := by
  apply c.adjacent (entry c.base G) (entryDef c.base (.constant G) (.var 0) (.var 1)) _ n
  have pair_move (x y : D) :
      pair c.base.pair (c.j x) (c.j y) = c.j (pair c.base.pair x y) := by
    apply c.base.ext
    intro u
    obtain ⟨z,rfl⟩ := c.j.surjective u
    rw [pair_mem c.base.pair,c.auto,pair_mem c.base.pair]
    exact or_congr c.j.injective.eq_iff c.j.injective.eq_iff
  intro x k
  unfold entry ordered sing
  rw [pair_move x x,pair_move x k,pair_move]
  have e := c.auto (ordered c.base.pair x k) G
  rw [fixed] at e
  exact e

end Chain

/-- Closed comparison conclusion with the only consistency hypothesis.
The quantifiers over G and n range over the model, including nonstandard n. -/
theorem comparison_of_consistency (hc : Ground.Consistent B) :
    ∃ (D : BM) (c : Chain D), ∀ G : D, c.j G = G → ∀ n : NatIn D,
      ∃ i : NatIn D, ∀ k : NatIn D, k < n →
        (entry c.base G (c.v i) k.val ↔
          entry c.base G (c.v ((clock D).next i)) k.val) := by
  obtain ⟨D⟩ := StrictHomogeneity.MacLane.source_consistency_iff.mp hc
  obtain ⟨c⟩ := chain_exists D
  exact ⟨D,c,c.stored⟩

end BoffaF.Obstruction
