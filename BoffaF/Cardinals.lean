import BoffaF.Rank

/-!
Cardinal classes bounded by a fixed stage. The vertices are represented
externally as sets of elements of the model. All the comparisons between
representatives use bijections coded by actual sets of that model.
-/

namespace BoffaF.Obstruction

open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

variable {M : Type} {E : M → M → Prop} {a b c p q r : M}

private noncomputable def composeMaps (f : BInternalBijection E a b)
    (g : BInternalBijection E b c) : BInternalBijection E a c where
  equiv := f.equiv.trans g.equiv
  graph := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant b)
      (bdef_and (bdef_rel_apply f.graph (.var 0) (.var 2))
        (bdef_rel_apply g.graph (.var 2) (.var 1))))
    intro v
    change (∃ y, E y b ∧ f.rel (v 0) y ∧ g.rel y (v 1)) ↔
      ∃ hx : E (v 0) a, (g.equiv (f.equiv ⟨v 0,hx⟩)).val = v 1
    constructor
    · rintro ⟨y, _, ⟨hx, he⟩, ⟨hy, hyz⟩⟩
      have eq : f.equiv ⟨v 0,hx⟩ = ⟨y,hy⟩ := Subtype.ext he
      refine ⟨hx, ?_⟩
      rw [eq]
      exact hyz
    · rintro ⟨hx, he⟩
      exact ⟨_, (f.equiv ⟨v 0,hx⟩).property, ⟨hx,rfl⟩,
        ⟨(f.equiv ⟨v 0,hx⟩).property,he⟩⟩

/-- Collect the bounded graph in the model, without Replacement. -/
theorem internalToCoded (h : BaseProperties E) (f : BInternalBijection E a b) :
    Equinumerous h.pair a b := by
  refine codedEquiv h a b (R := f.rel) f.graph ?_ ?_
  · intro x hx
    refine ⟨_, ⟨(f.equiv ⟨x,hx⟩).property, hx, rfl⟩, ?_⟩
    rintro z ⟨_, _, he⟩
    exact he.symm
  · intro y hy
    obtain ⟨⟨x,hx⟩,he⟩ := f.equiv.surjective ⟨y,hy⟩
    refine ⟨x, ⟨hx, hx, congrArg Subtype.val he⟩, ?_⟩
    rintro z ⟨hz, _, hez⟩
    have eq : f.equiv ⟨z,hz⟩ = ⟨y,hy⟩ := Subtype.ext hez
    exact congrArg Subtype.val (f.equiv.injective (eq.trans he.symm))

theorem eqCardSymm (h : BaseProperties E) (hab : Equinumerous h.pair a b) :
    Equinumerous h.pair b a := by
  obtain ⟨g,hg⟩ := hab
  exact internalToCoded h (BoundedBoffa.codedToInternal h.pair h.ext hg).symm

theorem eqCardTrans (h : BaseProperties E)
    (hab : Equinumerous h.pair a b) (hbc : Equinumerous h.pair b c) :
    Equinumerous h.pair a c := by
  obtain ⟨g,hg⟩ := hab
  obtain ⟨k,hk⟩ := hbc
  exact internalToCoded h (composeMaps
    (BoundedBoffa.codedToInternal h.pair h.ext hg)
    (BoundedBoffa.codedToInternal h.pair h.ext hk))

theorem eqCardPower (h : BaseProperties E) (hp : IsPowerSet E p a)
    (hq : IsPowerSet E q b) (hab : Equinumerous h.pair a b) :
    Equinumerous h.pair p q := by
  have : Nonempty M := ⟨a⟩
  obtain ⟨g,hg⟩ := hab
  exact internalToCoded h (BoundedBoffa.powerLift h.ext h.separation hp hq
    (BoundedBoffa.codedToInternal h.pair h.ext hg))

private theorem eqCardMap (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) (he : Equinumerous h.pair a b) :
    Equinumerous h.pair (j a) (j b) := by
  obtain ⟨g,hg⟩ := he
  have pp (x y : M) : pair h.pair (j x) (j y) = j (pair h.pair x y) := by
    apply h.ext
    intro u
    obtain ⟨z,rfl⟩ := j.surjective u
    rw [pair_mem h.pair, hj, pair_mem h.pair]
    exact or_congr j.injective.eq_iff j.injective.eq_iff
  have ed (x y : M) :
      E (ordered h.pair (j x) (j y)) (j g) ↔ E (ordered h.pair x y) g := by
    unfold ordered sing
    rw [pp x x, pp x y, pp, hj]
  refine ⟨j g, ?_, ?_⟩
  · intro u hu
    obtain ⟨x,rfl⟩ := j.surjective u
    obtain ⟨y, ⟨hy,hxy⟩, hyu⟩ := hg.1 x ((hj x a).1 hu)
    refine ⟨j y, ⟨(hj y b).2 hy, (ed x y).2 hxy⟩, ?_⟩
    intro v hv
    obtain ⟨z,rfl⟩ := j.surjective v
    exact congrArg j (hyu z ⟨(hj z b).1 hv.1, (ed x z).1 hv.2⟩)
  · intro v hv
    obtain ⟨y,rfl⟩ := j.surjective v
    obtain ⟨x, ⟨hx,hxy⟩, hxu⟩ := hg.2 y ((hj y b).1 hv)
    refine ⟨j x, ⟨(hj x a).2 hx, (ed x y).2 hxy⟩, ?_⟩
    intro u hu
    obtain ⟨z,rfl⟩ := j.surjective u
    exact congrArg j (hxu z ⟨(hj z a).1 hu.1, (ed z y).1 hu.2⟩)

private theorem inverseMem (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y) :
    ∀ x y, E (j.symm x) (j.symm y) ↔ E x y := by
  intro x y
  simpa using (hj (j.symm x) (j.symm y)).symm

private theorem mappedSubset (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hr : j r = r) (ha : Included E a r) : Included E (j a) r := by
  intro u hu
  obtain ⟨x,rfl⟩ := j.surjective u
  have hxr := (hj x r).2 (ha x ((hj x a).1 hu))
  rw [hr] at hxr
  exact hxr

def cardAt (h : BaseProperties E) (r a : M) : Set M :=
  {x | Included E x r ∧ Equinumerous h.pair x a}

private theorem uniqueEdge (E : M → M → Prop) (u g : M) (w : M → M) :
    (∃ y, E y u ∧ ∀ z, E z u → ((∃ q, E q g ∧ w z = q) ↔ z = y)) ↔
      ∃! y, E y u ∧ E (w y) g := by
  constructor
  · rintro ⟨y,hy,ho⟩
    obtain ⟨q,hq,he⟩ := (ho y hy).2 rfl
    refine ⟨y, ⟨hy,he.symm ▸ hq⟩, ?_⟩
    exact fun z hz => (ho z hz.1).1 ⟨_,hz.2,rfl⟩
  · rintro ⟨y,⟨hy,hw⟩,hu⟩
    refine ⟨y,hy,fun z hz => ?_⟩
    constructor
    · rintro ⟨q,hq,he⟩
      exact hu z ⟨hz,he.symm ▸ hq⟩
    · rintro rfl
      exact ⟨_,hw,rfl⟩

/-- The existential quantifier for the graph is bounded by W. -/
theorem boundedEquipollence (h : BaseProperties E) (W : M) :
    BDefRel E (fun x y => ∃ g, E g W ∧ CodedBijection h.pair x y g) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant W) (bdef_and
    (bdef_all (.var 0) (bdef_ex (.var 1) (bdef_all (.var 1)
      (bdef_iff (bdef_ex (.var 2)
        (bdef_ordered h.pair h.ext (.var 3) (.var 5) (.var 6)))
        (bdef_eq (.var 5) (.var 4))))))
    (bdef_all (.var 1) (bdef_ex (.var 0) (bdef_all (.var 0)
      (bdef_iff (bdef_ex (.var 2)
        (bdef_ordered h.pair h.ext (.var 5) (.var 3) (.var 6)))
        (bdef_eq (.var 5) (.var 4))))))))
  intro v
  apply exists_congr
  intro g
  apply and_congr_right
  intro _
  exact and_congr
    (forall_congr' fun x => imp_congr_right fun _ =>
      uniqueEdge E (v 1) g (fun y => ordered h.pair x y))
    (forall_congr' fun y => imp_congr_right fun _ =>
      uniqueEdge E (v 0) g (fun x => ordered h.pair x y))

/-- A bounded representative class is itself coded by an object of M.
Junk in a graph witnessing equipollence can be removed by a bounded cut. -/
theorem cardAt_internal (h : BaseProperties E) (ha : Included E a r) :
    ∃ C, ∀ x, E x C ↔ x ∈ cardAt h r a := by
  obtain ⟨U,hu⟩ := h.power r
  obtain ⟨V,hv⟩ := h.power U
  obtain ⟨W,hw⟩ := h.power V
  have hpair (x y : M) (hx : E x r) (hy : E y r) :
      E (pair h.pair x y) U := by
    apply (hu _).2
    intro z hz
    rcases (pair_mem h.pair x y z).1 hz with rfl | rfl
    · exact hx
    · exact hy
  have hordered (x y : M) (hx : E x r) (hy : E y r) :
      E (ordered h.pair x y) V := by
    apply (hv _).2
    intro z hz
    rcases (pair_mem h.pair (sing h.pair x) (pair h.pair x y) z).1 hz with eq | eq
    · rw [eq]
      exact hpair x x hx hx
    · rw [eq]
      exact hpair x y hx hy
  obtain ⟨C,hC⟩ := boundedCut h U
    (fun x => ∃ g, E g W ∧ CodedBijection h.pair x a g)
    (bdef_rel_apply (boundedEquipollence h W) (.var 0) (.constant a))
  refine ⟨C,fun x => ?_⟩
  rw [hC]
  constructor
  · rintro ⟨hx,g,_,hg⟩
    exact ⟨(hu x).1 hx,g,hg⟩
  · rintro ⟨hx,g,hg⟩
    obtain ⟨G,hG⟩ := boundedCut h V (fun z => E z g)
      (bdef_mem (.var 0) (.constant g))
    refine ⟨(hu x).2 hx,G,(hw G).2 (fun z hz => ((hG z).1 hz).1),?_,?_⟩
    · intro u huv
      obtain ⟨v,⟨hva,hg'⟩,huniq⟩ := hg.1 u huv
      exact ⟨v,⟨hva,(hG _).2 ⟨hordered u v (hx u huv) (ha v hva),hg'⟩⟩,
        fun z hz => huniq z ⟨hz.1,((hG _).1 hz.2).2⟩⟩
    · intro v hva
      obtain ⟨u,⟨hux,hg'⟩,huniq⟩ := hg.2 v hva
      exact ⟨u,⟨hux,(hG _).2 ⟨hordered u v (hx u hux) (ha v hva),hg'⟩⟩,
        fun z hz => huniq z ⟨hz.1,((hG _).1 hz.2).2⟩⟩

theorem cardAt_congr (h : BaseProperties E) (r : M) (he : Equinumerous h.pair a b) :
    cardAt h r a = cardAt h r b := by
  apply Set.ext
  intro x
  exact ⟨fun hx => ⟨hx.1, eqCardTrans h hx.2 he⟩,
    fun hx => ⟨hx.1, eqCardTrans h hx.2 (eqCardSymm h he)⟩⟩

theorem cardAt_image (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) (hr : j r = r) (a : M) :
    j '' (cardAt h r a) = cardAt h r (j a) := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨x, ⟨hx, he⟩, rfl⟩
    exact ⟨mappedSubset j hj hr hx, eqCardMap h j hj he⟩
  · rintro ⟨hz, he⟩
    have hr' : j.symm r = r := (congrArg j.symm hr.symm).trans (j.symm_apply_apply r)
    refine ⟨j.symm z, ⟨mappedSubset j.symm (inverseMem j hj) hr' hz, ?_⟩,
      j.apply_symm_apply z⟩
    have q := eqCardMap h j.symm (inverseMem j hj) he
    rw [j.symm_apply_apply] at q
    exact q

/-- The edge relation is partial. We make no assumption that every
power-set cardinal is again representable below the same bound. -/
def powerEdge (h : BaseProperties E) (r : M) (X Y : Set M) : Prop :=
  ∃ a b p, Included E a r ∧ Included E b r ∧ X = cardAt h r a ∧
    Y = cardAt h r b ∧ IsPowerSet E p a ∧ Equinumerous h.pair b p

theorem powerEdge_functional (h : BaseProperties E) {r : M} {X Y Z : Set M} :
    powerEdge h r X Y → powerEdge h r X Z → Y = Z := by
  rintro ⟨a,b,p,ha,_,hx,hy,hp,heb⟩ ⟨c,d,q,_,_,hx',hz,hq,hed⟩
  have ha' : a ∈ cardAt h r c := by
    rw [← hx', hx]
    exact ⟨ha, eqCardSelf h a⟩
  have ep := eqCardPower h hp hq ha'.2
  rw [hy,hz]
  exact cardAt_congr h r (eqCardTrans h (eqCardTrans h heb ep) (eqCardSymm h hed))

private theorem powerEdge_map (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) (hr : j r = r) {X Y : Set M} :
    powerEdge h r X Y → powerEdge h r (j '' X) (j '' Y) := by
  rintro ⟨a,b,p,ha,hb,rfl,rfl,hp,he⟩
  exact ⟨j a, j b, j p, mappedSubset j hj hr ha, mappedSubset j hj hr hb,
    cardAt_image h j hj hr a, cardAt_image h j hj hr b, BoundedBoffa.auto_power j hj hp,
    eqCardMap h j hj he⟩

theorem powerEdge_auto (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) {r : M} (hr : j r = r) (X Y : Set M) :
    powerEdge h r (j '' X) (j '' Y) ↔ powerEdge h r X Y := by
  refine ⟨?_, powerEdge_map h j hj hr⟩
  intro g
  have hr' : j.symm r = r := (congrArg j.symm hr.symm).trans (j.symm_apply_apply r)
  have step := powerEdge_map h j.symm (inverseMem j hj) hr' g
  have inv (Z : Set M) : j.symm '' (j '' Z) = Z := by
    apply Set.ext
    intro x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, he⟩
      rw [j.symm_apply_apply] at he
      exact he ▸ hz
    · intro hx
      exact ⟨j x, ⟨x, hx, rfl⟩, j.symm_apply_apply x⟩
  rw [inv X, inv Y] at step
  exact step

theorem first_edge (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) (a p r : M)
    (ha : RankOf E a r) (hr : j r = r) (hp : IsPowerSet E p a)
    (he : Equinumerous h.pair (j a) p) :
    powerEdge h r (cardAt h r a) (j '' (cardAt h r a)) :=
  ⟨a, j a, p, ha.2.1, mappedSubset j hj hr ha.2.1, rfl,
    cardAt_image h j hj hr a, hp, he⟩

theorem fixed_cardinal_graph (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (shift : ScottShift h.pair (LowerRank E) j) :
    ∃ r a, j r = r ∧ RankOf E a r ∧ (∃ x, E x a) ∧
      powerEdge h r (cardAt h r a) (j '' (cardAt h r a)) ∧
      (∀ X Y, powerEdge h r (j '' X) (j '' Y) ↔ powerEdge h r X Y) ∧
      (∀ X Y Z, powerEdge h r X Y → powerEdge h r X Z → Y = Z) := by
  obtain ⟨a,p,r,ha,hr,ne,hp,he⟩ := fixed_bound h j hj shift
  exact ⟨r,a,hr,ha,ne,first_edge h j hj a p r ha hr hp he,
    powerEdge_auto h j hj hr,fun _ _ _ => powerEdge_functional h⟩

end BoffaF.Obstruction
