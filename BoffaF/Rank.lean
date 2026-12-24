import RankExistence

/-!
A fixed rank for the Scott witness. Throughout this file the order on
stages is inclusion. No external well-foundedness of the model is assumed.
All uses of Separation work with bounded pure formulas and set parameters.
-/

namespace BoffaF.Obstruction

open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

variable {M : Type} {E : M → M → Prop}
variable {H K C D a b p r s x y z : M}

private theorem subset_trans (f : Included E x y) (g : Included E y z) :
    Included E x z := fun u hu => g u (f u hu)

private theorem subset_eq (h : BaseProperties E) (f : Included E x y)
    (g : Included E y x) : x = y := h.ext _ _ (fun u => ⟨f u, g u⟩)

private theorem lt_trans_inc (f : Proper E x y) (g : Proper E y z) :
    Proper E x z := ⟨subset_trans f.1 g.1, fun k => f.2 (subset_trans g.1 k)⟩

private theorem boundedInc {n : ℕ} (u v : Atom M n) :
    BDef E (fun w => Included E (u.eval id w) (v.eval id w)) := by
  apply bdef_congr (bdef_all u (bdef_mem (.var (Fin.last n)) (v.rename Fin.castSucc)))
  intro w
  have h (t : M) : Fin.snoc w t ∘ Fin.castSucc = w := by funext i; simp
  simp only [Atom.eval_rename, h, Included]
  simp [Atom.eval]

private theorem boundedLt {n : ℕ} (u v : Atom M n) :
    BDef E (fun w => Proper E (u.eval id w) (v.eval id w)) :=
  bdef_and (boundedInc u v) (bdef_not (boundedInc v u))

theorem boundedCut (h : BaseProperties E) (U : M) (P : M → Prop)
    (hd : BDef E (fun v : Fin 1 → M => P (v 0))) :
    ∃ A, ∀ z, E z A ↔ E z U ∧ P z := by
  have : Nonempty M := ⟨U⟩
  obtain ⟨φ, dφ, hφ⟩ := hd
  obtain ⟨A, hA⟩ := paramSeparation h.separation φ U dφ
  exact ⟨A, fun z => (hA z).trans (and_congr_right fun _ => hφ ![z])⟩

private theorem firstIn (h : BaseProperties E) (hH : Subhierarchy E H) (P : M → Prop)
    (hd : BDef E (fun v : Fin 1 → M => P (v 0))) (hne : ∃ z, E z H ∧ P z) :
    ∃ a, E a H ∧ P a ∧ ∀ z, E z H → P z → Included E a z := by
  obtain ⟨A, hA⟩ := boundedCut h H P hd
  obtain ⟨z, hz⟩ := hne
  obtain ⟨a, ha, hl⟩ := hH.2.2.1 A (fun u hu => ((hA u).mp hu).1)
    ⟨z, (hA z).mpr hz⟩
  exact ⟨a, ((hA a).mp ha).1, ((hA a).mp ha).2,
    fun u hu hpu => hl u ((hA u).mpr ⟨hu, hpu⟩)⟩

/-! A bounded relation can be collected as a graph inside P(P(a ∪ b)). -/

theorem graphCodeBound (h : BaseProperties E) (a b : M) :
    ∃ V, ∀ R : M → M → Prop, BDefRel E R →
      ∃ g, E g V ∧ ∀ x y, E x a → E y b → (E (ordered h.pair x y) g ↔ R x y) := by
  obtain ⟨u, hu⟩ := h.union (pair h.pair a b)
  obtain ⟨v, hv⟩ := h.power u
  obtain ⟨w, hw⟩ := h.power v
  have inW (x y : M) (hx : E x a) (hy : E y b) : E (ordered h.pair x y) w := by
    have xu : E x u := (hu x).2 ⟨a, (pair_mem h.pair a b a).2 (.inl rfl), hx⟩
    have yu : E y u := (hu y).2 ⟨b, (pair_mem h.pair a b b).2 (.inr rfl), hy⟩
    apply (hw _).2
    intro t ht
    apply (hv _).2
    intro z hz
    rcases (pair_mem h.pair (sing h.pair x) (pair h.pair x y) t).1 ht with he | he
    · rw [he] at hz
      rw [(sing_mem h.pair x z).1 hz]
      exact xu
    · rw [he] at hz
      rcases (pair_mem h.pair x y z).1 hz with rfl | rfl
      · exact xu
      · exact yu
  obtain ⟨V,hV⟩ := h.power w
  refine ⟨V, ?_⟩
  intro R hd
  let P : M → Prop := fun z =>
    ∃ x, E x a ∧ ∃ y, E y b ∧ R x y ∧ ordered h.pair x y = z
  have dh : BDef E (fun t : Fin 1 → M => P (t 0)) := by
    apply bdef_congr (bdef_ex (.constant a) (bdef_ex (.constant b)
      (bdef_and (bdef_rel_apply hd (.var 1) (.var 2))
        (bdef_ordered h.pair h.ext (.var 1) (.var 2) (.var 0)))))
    intro t
    rfl
  obtain ⟨g, hg⟩ := boundedCut h w P dh
  refine ⟨g, (hV g).2 (fun z hz => ((hg z).1 hz).1), fun x y hx hy => ?_⟩
  rw [hg]
  constructor
  · rintro ⟨_, u', _, v', _, hR, eq⟩
    have hxy : (u', v') = (x, y) :=
      ordered_injective h.pair (a₁ := (u',v')) (a₂ := (x,y)) eq
    have h₁ : u' = x := congrArg Prod.fst hxy
    have h₂ : v' = y := congrArg Prod.snd hxy
    rw [h₁, h₂] at hR
    exact hR
  · intro hR
    exact ⟨inW x y hx hy, x, hx, y, hy, hR, rfl⟩

theorem graphCode (h : BaseProperties E) (a b : M) {R : M → M → Prop}
    (hd : BDefRel E R) :
    ∃ g, ∀ x y, E x a → E y b → (E (ordered h.pair x y) g ↔ R x y) := by
  obtain ⟨_,build⟩ := graphCodeBound h a b
  obtain ⟨g,_,hg⟩ := build R hd
  exact ⟨g,hg⟩

theorem codedEquiv (h : BaseProperties E) (a b : M) {R : M → M → Prop}
    (hd : BDefRel E R)
    (hf : ∀ x, E x a → ∃! y, E y b ∧ R x y)
    (hg : ∀ y, E y b → ∃! x, E x a ∧ R x y) :
    Equinumerous h.pair a b := by
  obtain ⟨g, hc⟩ := graphCode h a b hd
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, ⟨hy, hxy⟩, hu⟩ := hf x hx
    exact ⟨y, ⟨hy, (hc x y hx hy).2 hxy⟩, fun z hz =>
      hu z ⟨hz.1, (hc x z hx hz.1).1 hz.2⟩⟩
  · intro y hy
    obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := hg y hy
    exact ⟨x, ⟨hx, (hc x y hx hy).2 hxy⟩, fun z hz =>
      hu z ⟨hz.1, (hc z y hz.1 hy).1 hz.2⟩⟩

theorem eqCardSelf (h : BaseProperties E) (a : M) :
    Equinumerous h.pair a a := by
  apply codedEquiv h a a (R := fun x y => x = y)
  · exact bdef_eq (.var 0) (.var 1)
  · exact fun x hx => ⟨x, ⟨hx, rfl⟩, fun _ hy => hy.2.symm⟩
  · exact fun x hx => ⟨x, ⟨hx, rfl⟩, fun _ hy => hy.2⟩

/-- Pull the singleton image back along the given coded bijection. -/
private theorem singletonCopy (h : BaseProperties E) (hp : IsPowerSet E p a)
    (hs : Equinumerous h.pair s p) :
    ∃ b, Included E b s ∧ Equinumerous h.pair b a := by
  obtain ⟨g, hg⟩ := hs
  let R : M → M → Prop := fun x y => ∃ t, E t p ∧ sing h.pair y = t ∧
    ∃ q, E q g ∧ ordered h.pair x t = q
  have hd : BDefRel E R := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant p)
      (bdef_and (bdef_pair h.pair h.ext (.var 1) (.var 1) (.var 2))
        (bdef_ex (.constant g) (bdef_ordered h.pair h.ext (.var 0) (.var 2) (.var 3)))))
    intro v
    rfl
  have sp (y : M) (hy : E y a) : E (sing h.pair y) p := by
    apply (hp _).2
    intro z hz
    rw [(sing_mem h.pair y z).1 hz]
    exact hy
  have spec (x y : M) (hy : E y a) :
      R x y ↔ E (ordered h.pair x (sing h.pair y)) g := by
    constructor
    · rintro ⟨t, _, ht, q, hq, eq⟩
      rw [ht, eq]
      exact hq
    · intro hh
      exact ⟨_, sp y hy, rfl, _, hh, rfl⟩
  have dh : BDef E (fun v : Fin 1 → M => ∃ y, E y a ∧ R (v 0) y) := by
    apply bdef_congr (bdef_ex (.constant a) (bdef_rel_apply hd (.var 0) (.var 1)))
    intro v
    rfl
  obtain ⟨b, hb⟩ := boundedCut h s (fun x => ∃ y, E y a ∧ R x y) dh
  refine ⟨b, fun x hx => ((hb x).1 hx).1, codedEquiv h b a hd ?_ ?_⟩
  · intro x hx
    obtain ⟨hxs, y, hy, hxy⟩ := (hb x).1 hx
    obtain ⟨u, _, hu⟩ := hg.1 x hxs
    refine ⟨y, ⟨hy, hxy⟩, ?_⟩
    rintro z ⟨hz, hxz⟩
    apply sing_injective h.pair
    exact (hu _ ⟨sp z hz, (spec x z hz).1 hxz⟩).trans
      (hu _ ⟨sp y hy, (spec x y hy).1 hxy⟩).symm
  · intro y hy
    obtain ⟨x, ⟨hx, hxy⟩, hu⟩ := hg.2 _ (sp y hy)
    have hr := (spec x y hy).2 hxy
    refine ⟨x, ⟨(hb x).2 ⟨hx, y, hy, hr⟩, hr⟩, ?_⟩
    rintro z ⟨hz, hzy⟩
    exact hu z ⟨((hb z).1 hz).1, (spec z y hy).1 hzy⟩

/-! Internal alternating colors on a subhierarchy.

A color is represented by a subset of H. A stage with no immediate
predecessor is uncolored. At a successor the bit is toggled. -/

private def bit (E : M → M → Prop) (H C x : M) : Prop :=
  ∃ z, E z H ∧ Immediate E H z x ∧ ¬ E z C

private def correct (E : M → M → Prop) (H C x : M) : Prop :=
  E x C ↔ bit E H C x

private def before (E : M → M → Prop) (H C x : M) : Prop :=
  ∀ y, E y H → Proper E y x → correct E H C y

private def coloring (E : M → M → Prop) (H C : M) : Prop :=
  ∀ x, E x H → correct E H C x

private theorem boundedImm (H : M) :
    BDefRel E (Immediate E H) := by
  unfold BDefRel
  apply bdef_congr (bdef_and (boundedLt (.var 0) (.var 1))
    (bdef_all (.constant H) (bdef_imp (boundedLt (.var 0) (.var 2))
      (boundedInc (.var 1) (.var 2)))))
  intro v
  rfl

private theorem boundedBit (H : M) :
    BDefRel E (bit E H) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant H)
    (bdef_and (bdef_rel_apply (boundedImm H) (.var 2) (.var 1))
      (bdef_not (bdef_mem (.var 2) (.var 0)))))
  intro v
  rfl

private theorem boundedCorrect (H : M) : BDefRel E (correct E H) :=
  bdef_iff (bdef_mem (.var 1) (.var 0)) (boundedBit H)

private theorem boundedBefore (H : M) : BDefRel E (before E H) := by
  unfold BDefRel
  apply bdef_congr (bdef_all (.constant H)
    (bdef_imp (boundedLt (.var 2) (.var 1))
      (bdef_rel_apply (boundedCorrect H) (.var 0) (.var 2))))
  intro v
  rfl

/-- If the two rules are correct below x, any disagreement below x has
a least member, and the preceding bits there must agree. -/
private theorem sameBit (h : BaseProperties E) (hH : Subhierarchy E H)
    (hC : before E H C x) (hD : before E H D x) :
    bit E H C x ↔ bit E H D x := by
  have transport (u : M)
      (prev : ∀ v, E v H → Proper E v u → (E v C ↔ E v D)) :
      bit E H C u ↔ bit E H D u := by
    constructor
    · rintro ⟨v, hv, hi, hn⟩
      exact ⟨v, hv, hi, fun hd => hn ((prev v hv hi.1).2 hd)⟩
    · rintro ⟨v, hv, hi, hn⟩
      exact ⟨v, hv, hi, fun hc => hn ((prev v hv hi.1).1 hc)⟩
  apply transport
  intro y hy hyx
  by_contra hne
  have hd : BDef E (fun w : Fin 1 → M =>
      Proper E (w 0) x ∧ ¬ (E (w 0) C ↔ E (w 0) D)) :=
    bdef_and (boundedLt (.var 0) (.constant x))
      (bdef_not (bdef_iff (bdef_mem (.var 0) (.constant C))
        (bdef_mem (.var 0) (.constant D))))
  obtain ⟨u, hu, ⟨hux, hdiff⟩, hmin⟩ :=
    firstIn h hH (fun t => Proper E t x ∧ ¬ (E t C ↔ E t D)) hd ⟨y, hy, hyx, hne⟩
  apply hdiff
  refine (hC u hu hux).trans ((transport u ?_).trans (hD u hu hux).symm)
  intro v hv hvu
  by_contra hbad
  exact hvu.2 (hmin v hv ⟨lt_trans_inc hvu hux, hbad⟩)

/-- D(x) is the bit prescribed by any internal set correct strictly
below x. At a first failure D itself would be such a witness. -/
private theorem coloringExists (h : BaseProperties E) (hH : Subhierarchy E H) :
    ∃ D, coloring E H D := by
  obtain ⟨P, hP⟩ := h.power H
  let rule : M → Prop := fun x => ∃ C, E C P ∧ before E H C x ∧ bit E H C x
  have hd : BDef E (fun w : Fin 1 → M => rule (w 0)) := by
    apply bdef_congr (bdef_ex (.constant P)
      (bdef_and (bdef_rel_apply (boundedBefore H) (.var 1) (.var 0))
        (bdef_rel_apply (boundedBit H) (.var 1) (.var 0))))
    intro w
    rfl
  obtain ⟨D, hD⟩ := boundedCut h H rule hd
  have hDP : E D P := (hP D).2 (fun z hz => ((hD z).1 hz).1)
  refine ⟨D, ?_⟩
  intro x hx
  by_contra hn
  obtain ⟨y, hy, hbad, hmin⟩ := firstIn h hH (fun z => ¬ correct E H D z)
    (bdef_not (bdef_rel_apply (boundedCorrect H) (.constant D) (.var 0))) ⟨x, hx, hn⟩
  have prior : before E H D y := by
    intro z hz hzy
    by_contra he
    exact hzy.2 (hmin z hz he)
  apply hbad
  constructor
  · intro hdy
    obtain ⟨_, C, _, hC, hb⟩ := (hD y).1 hdy
    exact (sameBit h hH hC prior).1 hb
  · intro hb
    exact (hD y).2 ⟨hy, D, hDP, prior, hb⟩

private theorem agreeReverse (hx : Agrees E H K x) : Agrees E K H x :=
  ⟨hx.2.1, hx.1, hx.2.2.2, hx.2.2.1⟩

private theorem immediateAcross (hK : Subhierarchy E K) (hx : Agrees E H K x)
    (hi : Immediate E H y x) : Immediate E K y x := by
  refine ⟨hi.1, ?_⟩
  intro z hz hyz
  by_contra hn
  have hzx : Proper E z x := ⟨hK.2.1 x hx.2.1 z hz hn, hn⟩
  exact hn (hi.2 z (hx.2.2.2 z hz hzx) hyz)

private theorem bitAcross (hH : Subhierarchy E H) (hK : Subhierarchy E K)
    (hx : Agrees E H K x) (D : M) : bit E H D x ↔ bit E K D x := by
  constructor
  · rintro ⟨z, hz, hi, hn⟩
    exact ⟨z, hx.2.2.1 z hz hi.1, immediateAcross hK hx hi, hn⟩
  · rintro ⟨z, hz, hi, hn⟩
    exact ⟨z, hx.2.2.2 z hz hi.1, immediateAcross hH (agreeReverse hx) hi, hn⟩

private theorem restrictColor (h : BaseProperties E) (hH : Subhierarchy E H)
    (hK : Subhierarchy E K) (hC : coloring E H C) (hD : coloring E K D)
    (small : ∀ y, E y H → Agrees E H K y) (hx : E x H) :
    E x C ↔ E x D := by
  have dr : coloring E H D := by
    intro y hy
    have hag := small y hy
    exact (hD y hag.2.1).trans (bitAcross hH hK hag D).symm
  have hc : before E H C x := fun y hy _ => hC y hy
  have hd : before E H D x := fun y hy _ => dr y hy
  exact (hC x hx).trans ((sameBit h hH hc hd).trans (dr x hx).symm)

private theorem colorUnique (h : BaseProperties E) (hH : Subhierarchy E H)
    (hK : Subhierarchy E K) (hC : coloring E H C) (hD : coloring E K D)
    (hx : E x H) (hx' : E x K) : E x C ↔ E x D := by
  rcases compare_hierarchies h hH hK with hh | hk
  · exact restrictColor h hH hK hC hD hh hx
  · exact (restrictColor h hK hH hD hC hk hx').symm

private theorem preservePure (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {n : ℕ} (φ : Fml Empty n) (v : Fin n → M) :
    φ.eval E Empty.elim (j ∘ v) ↔ φ.eval E Empty.elim v := by
  have ht : (⇑j) ∘ (Empty.elim : Empty → M) = (Empty.elim : Empty → M) := by
    funext t
    exact Empty.elim t
  have q := eval_auto j hj (φ.mapConsts (Empty.elim : Empty → M)) v
  simp only [Fml.eval_mapConsts, ht, Function.id_comp] at q
  exact q

private theorem rankAuto (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hr : RankOf E a r) : RankOf E (j a) (j r) := by
  have q := preservePure j hj (rankOfF (n := 2) 0 1) ![a,r]
  simp only [eval_rankOfF] at q
  exact q.2 hr

private theorem immediateAuto (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (H x y : M) : Immediate E (j H) (j x) (j y) ↔ Immediate E H x y := by
  have q := preservePure j hj (immediateF (n := 3) 0 1 2) ![H,x,y]
  simp only [eval_immediateF] at q
  exact q

private theorem colorAuto (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hC : coloring E H C) : coloring E (j H) (j C) := by
  intro y hy
  obtain ⟨x,rfl⟩ := j.surjective y
  refine (hj x C).trans ((hC x ((hj x H).1 hy)).trans ?_)
  constructor
  · rintro ⟨z, hz, hi, hn⟩
    exact ⟨j z, (hj z H).2 hz, (immediateAuto j hj H z x).2 hi,
      fun q => hn ((hj z C).1 q)⟩
  · rintro ⟨u, hu, hi, hn⟩
    obtain ⟨z,rfl⟩ := j.surjective u
    exact ⟨z, (hj z H).1 hu, (immediateAuto j hj H z x).1 hi,
      fun q => hn ((hj z C).2 q)⟩

/-- No automorphism takes a stage to its immediate successor, including
at nonstandard stages. The automorphism is used only after the coloring
has been constructed in the pure reduct. -/
theorem no_successor_shift (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hH : Subhierarchy E H) (hr : E r H) (hs : E (j r) H)
    (hi : Immediate E H r (j r)) : False := by
  obtain ⟨C, hc⟩ := coloringExists h hH
  have hjH : Subhierarchy E (j H) := by
    have q := preservePure j hj (hierarchyF (n := 1) 0) ![H]
    simp only [eval_hierarchyF] at q
    exact q.2 hH
  have fixBit : E (j r) C ↔ E r C :=
    (colorUnique h hH hjH hc (colorAuto j hj hc) hs ((hj r H).2 hr)).trans (hj r C)
  have toggle : E (j r) C ↔ ¬ E r C := by
    refine (hc (j r) hs).trans ?_
    constructor
    · rintro ⟨z, hz, hzj, hn⟩
      have hzr : Included E z r := by
        by_contra he
        exact hzj.1.2 (hi.2 z hz ⟨hH.2.1 z hz r hr he, he⟩)
      have hrz : Included E r z := by
        by_contra he
        exact hi.1.2 (hzj.2 r hr ⟨hzr, he⟩)
      rw [subset_eq h hzr hrz] at hn
      exact hn
    · exact fun hn => ⟨r, hr, hi, hn⟩
  have hn : ¬ E r C := fun hh => toggle.1 (fixBit.2 hh) hh
  exact hn (fixBit.1 (toggle.2 hn))

/-- The actual Scott representative has a fixed rank. The lower inequality
uses the inverse image of the singletons, and the upper uses minimality
of the shifted representative among copies of the power set. -/
theorem fixed_rank (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) {κ a p r : M}
    (ha : E a κ) (hk : ScottOf h.pair (LowerRank E) κ a)
    (hp : IsPowerSet E p a) (hs : ScottOf h.pair (LowerRank E) (j κ) p)
    (hr : RankOf E a r) : j r = r := by
  obtain ⟨hjp, hmin⟩ := (hs.2 (j a)).1 ((hj a κ).2 ha)
  have hjr := rankAuto j hj hr
  have hlow : Included E r (j r) := by
    by_contra hn
    obtain ⟨b, hb, heq⟩ := singletonCopy h hp hjp
    obtain ⟨t, ht, _⟩ := rank_exists_unique h b
    have htj := ht.2.2 _ hjr.1 (subset_trans hb hjr.2.1)
    have hjl : Included E (j r) r := by
      obtain ⟨H, hH, hu⟩ := hr.1
      exact (earlier_stage h hH hu hjr.1 hn).2.1
    apply ((hk.2 a).1 ha).2 b heq
    exact ⟨t, r, ht, hr, subset_trans htj hjl, fun hrt => hn (subset_trans hrt htj)⟩
  apply subset_eq h _ hlow
  by_contra hn
  obtain ⟨H, hH, hjH⟩ := hjr.1
  have hrH := (earlier_stage h hH hjH hr.1 hn).1
  obtain ⟨t, ht, hrt, leastT⟩ :=
    firstIn h hH (fun z => Proper E r z) (boundedLt (.constant r) (.var 0))
      ⟨j r, hjH, hlow, hn⟩
  have hi : Immediate E H r t := ⟨hrt, leastT⟩
  have htP := hH.2.2.2.1 r hrH t ht hi
  have hpt : Included E p t := by
    intro z hz
    exact (htP z).2 (subset_trans ((hp z).1 hz) hr.2.1)
  have hle : Included E (j r) t := by
    by_contra hne
    obtain ⟨q, hq, _⟩ := rank_exists_unique h p
    have hqt := hq.2.2 t ⟨H, hH, ht⟩ hpt
    apply hmin p (eqCardSelf h p)
    exact ⟨q, j r, hq, hjr, subset_trans hqt (leastT _ hjH ⟨hlow, hn⟩),
      fun hjq => hne (subset_trans hjq hqt)⟩
  have eq : t = j r := subset_eq h (leastT _ hjH ⟨hlow, hn⟩) hle
  exact no_successor_shift h j hj hH hrH hjH (eq ▸ hi)

/-- Entry point taking the semantic source condition of MacLane.boffa_iff. -/
theorem fixed_bound (h : BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (shift : ScottShift h.pair (LowerRank E) j) :
    ∃ a p r, RankOf E a r ∧ j r = r ∧ (∃ x, E x a) ∧
      IsPowerSet E p a ∧ Equinumerous h.pair (j a) p := by
  obtain ⟨κ, a, p, ha, hk, hp, hs⟩ := shift
  obtain ⟨r, hr, _⟩ := rank_exists_unique h a
  have hje := ((hs.2 (j a)).1 ((hj a κ).2 ha)).1
  refine ⟨a, p, r, hr, fixed_rank h j hj ha hk hp hs hr, ?_, hp, hje⟩
  obtain ⟨g, hg⟩ := hje
  have hpa : E a p := (hp a).2 (fun _ hh => hh)
  obtain ⟨u, ⟨hu, _⟩, _⟩ := hg.2 a hpa
  obtain ⟨x, rfl⟩ := j.surjective u
  exact ⟨x, (hj x a).1 hu⟩

end BoffaF.Obstruction
