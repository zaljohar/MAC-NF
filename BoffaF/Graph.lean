import BoffaF.Cardinals

/-!
The partial power-set graph has a bounded definition on internal vertex
codes. The ambient set V is P(P(r)). It is harmless that many members of
V do not code cardinal classes, since those members have no outgoing edge.
-/

namespace BoffaF.Obstruction

open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

variable {M : Type} {E : M → M → Prop}

/-- A common set of possible graphs works for *all* subsets of the two
factors. A witness for equipollence may contain junk outside the product.
Intersect it with a bound on the ordered pairs before using it. -/
theorem equipollenceOn (h : BaseProperties E) (u v : M) :
    ∃ R : M → M → Prop, BDefRel E R ∧
      ∀ a b, Included E a u → Included E b v →
        (R a b ↔ Equinumerous h.pair a b) := by
  obtain ⟨w,hw⟩ := h.union (pair h.pair u v)
  obtain ⟨p,hp⟩ := h.power w
  obtain ⟨q,hq⟩ := h.power p
  obtain ⟨W,hW⟩ := h.power q
  have pairs (x y : M) (hx : E x u) (hy : E y v) :
      E (ordered h.pair x y) q := by
    have xw := (hw x).2 ⟨u,(pair_mem h.pair u v u).2 (.inl rfl),hx⟩
    have yw := (hw y).2 ⟨v,(pair_mem h.pair u v v).2 (.inr rfl),hy⟩
    apply (hq _).2
    intro t ht
    apply (hp _).2
    intro z hz
    rcases (pair_mem h.pair (sing h.pair x) (pair h.pair x y) t).1 ht with e | e
    · rw [e] at hz
      rw [(sing_mem h.pair x z).1 hz]
      exact xw
    · rw [e] at hz
      rcases (pair_mem h.pair x y z).1 hz with rfl | rfl
      · exact xw
      · exact yw
  refine ⟨_, boundedEquipollence h W, ?_⟩
  intro a b ha hb
  constructor
  · rintro ⟨g,_,hg⟩
    exact ⟨g,hg⟩
  · rintro ⟨g,hg⟩
    obtain ⟨G,hG⟩ := boundedCut h q (fun z => E z g)
      (bdef_mem (.var 0) (.constant g))
    have keep (x y : M) (hx : E x a) (hy : E y b) :
        E (ordered h.pair x y) G ↔ E (ordered h.pair x y) g := by
      rw [hG, and_iff_right (pairs x y (ha x hx) (hb y hy))]
    refine ⟨G, (hW G).2 (fun z hz => ((hG z).1 hz).1), ?_, ?_⟩
    · intro x hx
      obtain ⟨y,⟨hy,hxy⟩,un⟩ := hg.1 x hx
      exact ⟨y,⟨hy,(keep x y hx hy).2 hxy⟩,
        fun z hz => un z ⟨hz.1, (keep x z hx hz.1).1 hz.2⟩⟩
    · intro y hy
      obtain ⟨x,⟨hx,hxy⟩,un⟩ := hg.2 y hy
      exact ⟨x,⟨hx,(keep x y hx hy).2 hxy⟩,
        fun z hz => un z ⟨hz.1, (keep z y hz.1 hy).1 hz.2⟩⟩

private theorem classOn (h : BaseProperties E) {r U V : M}
    (hu : IsPowerSet E U r) (hv : IsPowerSet E V U) :
    ∃ C : M → M → Prop, BDefRel E C ∧
      ∀ x a, E x V → E a U → (C x a ↔ {z | E z x} = cardAt h r a) := by
  obtain ⟨R,dR,hR⟩ := equipollenceOn h r r
  let C := fun x a => ∀ z, E z U → (E z x ↔ R z a)
  have dC : BDefRel E C := by
    unfold BDefRel
    apply bdef_congr (bdef_all (.constant U)
      (bdef_iff (bdef_mem (.var 2) (.var 0)) (bdef_rel_apply dR (.var 2) (.var 1))))
    intro _
    rfl
  refine ⟨C,dC,?_⟩
  intro x a hx ha
  constructor
  · intro hc
    apply Set.ext
    intro z
    change E z x ↔ Included E z r ∧ Equinumerous h.pair z a
    constructor
    · intro hz
      have zu := (hv x).1 hx z hz
      have zr := (hu z).1 zu
      exact ⟨zr,(hR z a zr ((hu a).1 ha)).1 ((hc z zu).1 hz)⟩
    · rintro ⟨hz,he⟩
      exact (hc z ((hu z).2 hz)).2 ((hR z a hz ((hu a).1 ha)).2 he)
  · intro e z hz
    have eq := Set.ext_iff.mp e z
    change E z x ↔ Included E z r ∧ Equinumerous h.pair z a at eq
    exact eq.trans ((and_iff_right ((hu z).1 hz)).trans
      (hR z a ((hu z).1 hz) ((hu a).1 ha)).symm)

private theorem powerOn {r U V : M} (hu : IsPowerSet E U r)
    (hv : IsPowerSet E V U) :
    ∃ P : M → M → Prop, BDefRel E P ∧
      ∀ p a, E p V → E a U → (P p a ↔ IsPowerSet E p a) := by
  let P := fun p a => ∀ z, E z U → (E z p ↔ Included E z a)
  have dP : BDefRel E P := by
    unfold BDefRel
    apply bdef_congr (bdef_all (.constant U) (bdef_iff (bdef_mem (.var 2) (.var 0))
      (bdef_all (.var 2) (bdef_mem (.var 3) (.var 1)))))
    intro _
    rfl
  refine ⟨P,dP,?_⟩
  intro p a hp ha
  constructor
  · intro H z
    constructor
    · intro hz
      exact (H z ((hv p).1 hp z hz)).1 hz
    · intro sub
      have zu := (hu z).2 (fun t ht => (hu a).1 ha t (sub t ht))
      exact (H z zu).2 sub
  · exact fun pow z _ => pow z

private theorem power_fixed (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) {r U : M}
    (hr : j r = r) (hu : IsPowerSet E U r) : j U = U := by
  have e := BoundedBoffa.auto_power j hj hu
  rw [hr] at e
  exact h.ext _ _ (fun z => (e z).trans (hu z).symm)

theorem powerGraph (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) {r : M} (hr : j r = r) :
    ∃ V : M, j V = V ∧
      (∀ X Y, powerEdge h r X Y → ∃ x y, E x V ∧ E y V ∧
        X = {z | E z x} ∧ Y = {z | E z y}) ∧
      BDefRel E (fun x y => E x V ∧ E y V ∧
        powerEdge h r {z | E z x} {z | E z y}) := by
  obtain ⟨U,hu⟩ := h.power r
  obtain ⟨V,hv⟩ := h.power U
  have hU := power_fixed h j hj hr hu
  refine ⟨V, power_fixed h j hj hU hv, ?_, ?_⟩
  · have rep (a : M) (ha : Included E a r) :
        ∃ x, E x V ∧ cardAt h r a = {z | E z x} := by
      obtain ⟨x,hx⟩ := cardAt_internal h ha
      exact ⟨x, (hv x).2 (fun z hz => (hu z).2 ((hx z).1 hz).1),
        Set.ext (fun z => (hx z).symm)⟩
    rintro X Y ⟨a,b,_,ha,hb,rfl,rfl,_,_⟩
    obtain ⟨x,hx,ex⟩ := rep a ha
    obtain ⟨y,hy,ey⟩ := rep b hb
    exact ⟨x,y,hx,hy,ex,ey⟩
  · obtain ⟨C,dC,hC⟩ := classOn h hu hv
    obtain ⟨P,dP,hP⟩ := powerOn hu hv
    obtain ⟨R,dR,hR⟩ := equipollenceOn h r U
    unfold BDefRel
    have tests := bdef_and (n := 5) (bdef_rel_apply dC (.var 0) (.var 2))
      (bdef_and (bdef_rel_apply dC (.var 1) (.var 3))
        (bdef_and (bdef_rel_apply dP (.var 4) (.var 2))
          (bdef_rel_apply dR (.var 3) (.var 4))))
    have witnesses := bdef_ex (n := 2) (.constant U)
      (bdef_ex (.constant U) (bdef_ex (.constant V) tests))
    apply bdef_congr (bdef_and (bdef_mem (.var 0) (.constant V))
      (bdef_and (bdef_mem (.var 1) (.constant V)) witnesses))
    intro w
    change (E (w 0) V ∧ E (w 1) V ∧ ∃ a, E a U ∧ ∃ b, E b U ∧ ∃ p, E p V ∧
      C (w 0) a ∧ C (w 1) b ∧ P p a ∧ R b p) ↔ _
    apply and_congr_right
    intro hx
    apply and_congr_right
    intro hy
    constructor
    · rintro ⟨a,ha,b,hb,p,hp,xa,yb,pa,bp⟩
      exact ⟨a,b,p,(hu a).1 ha,(hu b).1 hb,(hC _ _ hx ha).1 xa,
        (hC _ _ hy hb).1 yb, (hP p a hp ha).1 pa,
        (hR b p ((hu b).1 hb) ((hv p).1 hp)).1 bp⟩
    · rintro ⟨a,b,p,ha,hb,xa,yb,pa,bp⟩
      have sub : Included E p U :=
        fun z hz => (hu z).2 (fun t ht => ha t ((pa z).1 hz t ht))
      have hp := (hv p).2 sub
      have au := (hu a).2 ha
      have bu := (hu b).2 hb
      exact ⟨a,au,b,bu,p,hp,(hC _ _ hx au).2 xa,(hC _ _ hy bu).2 yb,
        (hP _ _ hp au).2 pa, (hR _ _ hb sub).2 bp⟩

end BoffaF.Obstruction
