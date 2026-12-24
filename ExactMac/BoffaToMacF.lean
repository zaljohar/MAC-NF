import ExactMac.MacF

/-!
# From the Scott shift to the seven external clauses

Choose the Scott representative S and put p = P(S). The shift gives a
coded bijection f from j(S) to p. Define F(x,y) by f(j(x)) = y.

Images and inverse images under F are internal sets, obtained by applying
the automorphism to whole sets and using the bounded definition of f.
This handles the two successive uses of F in UIRS as well. First collect
pairs from j(S) whose f-values overlap. Pull this collection back under
j and then take its F-preimage.

No Separation predicate below contains a symbol for j or F.
-/

namespace ExactMac

open StrictHomogeneity StrictHomogeneity.DefinableMaps
open StrictHomogeneity.BoundedBoffa

namespace ScottExpansion

variable {M : Type} {E : M → M → Prop}

private theorem cut (h : MacLane.BaseProperties E) (U : M) (P : M → Prop)
    (hd : BDef E (fun v : Fin 1 → M => P (v 0))) :
    ∃ A, ∀ z, E z A ↔ E z U ∧ P z := by
  letI : Nonempty M := ⟨U⟩
  obtain ⟨φ,dφ,hφ⟩ := hd
  obtain ⟨A,hA⟩ := paramSeparation h.separation φ U dφ
  exact ⟨A, fun z => (hA z).trans (and_congr_right fun _ => hφ ![z])⟩

private theorem pairDef (h : MacLane.BaseProperties E) {n : ℕ} (a b t : Atom M n) :
    BDef E (fun ρ => FPair E (a.eval id ρ) (b.eval id ρ) (t.eval id ρ)) := by
  apply bdef_congr (bdef_pair h.pair h.ext a b t)
  intro ρ
  constructor
  · intro he z
    rw [← he]
    exact pair_mem h.pair _ _ _
  · intro ht
    exact h.ext _ _ (fun z => (pair_mem h.pair _ _ z).trans (ht z).symm)

private theorem pairShift (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (a b t : M) :
    FPair E (j a) (j b) (j t) ↔ FPair E a b t := by
  have eqj (w z : M) : j w = j z ↔ w = z := ⟨fun e => j.injective e,congrArg j⟩
  constructor
  · intro h z
    exact (hj z t).symm.trans ((h (j z)).trans
      (or_congr (eqj z a) (eqj z b)))
  · intro h z
    obtain ⟨w,rfl⟩ := j.surjective z
    exact (hj w t).trans ((h w).trans
      (or_congr (eqj w a).symm (eqj w b).symm))

/-- Collect f-images of members of j(A) by a bounded cut of p. -/
private theorem imageSet (h : MacLane.BaseProperties E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {S p : M} (f : BInternalBijection E (j S) p) (A : M) :
    ∃ B, ∀ y, E y B ↔ ∃ x, E x A ∧ f.rel (j x) y := by
  let P := fun y => ∃ t, E t (j A) ∧ f.rel t y
  have hd : BDef E (fun v : Fin 1 → M => P (v 0)) := by
    apply bdef_congr (bdef_ex (.constant (j A))
      (bdef_rel_apply f.graph (.var 1) (.var 0)))
    intro v
    rfl
  obtain ⟨B,hB⟩ := cut h p P hd
  refine ⟨B,fun y => ?_⟩
  rw [hB]
  constructor
  · rintro ⟨_,t,ht,hr⟩
    obtain ⟨x,rfl⟩ := j.surjective t
    exact ⟨x,(hj x A).mp ht,hr⟩
  · rintro ⟨x,hx,hr⟩
    exact ⟨f.rel_right hr,j x,(hj x A).mpr hx,hr⟩

/-- Cut j(S) by the bounded graph of f and then apply the inverse shift. -/
private theorem preimageSet (h : MacLane.BaseProperties E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {S p : M} (f : BInternalBijection E (j S) p) (B : M) :
    ∃ A, ∀ x, E x A ↔ ∃ y, E y B ∧ f.rel (j x) y := by
  let P := fun t => ∃ y, E y B ∧ f.rel t y
  have hd : BDef E (fun v : Fin 1 → M => P (v 0)) := by
    apply bdef_congr (bdef_ex (.constant B)
      (bdef_rel_apply f.graph (.var 0) (.var 1)))
    intro v
    rfl
  obtain ⟨D,hD⟩ := cut h (j S) P hd
  refine ⟨j.symm D,fun x => ?_⟩
  rw [← hj x (j.symm D), j.apply_symm_apply, hD]
  exact ⟨And.right,fun ⟨y,hy,hr⟩ => ⟨f.rel_left hr,y,hy,hr⟩⟩

private theorem unionSet (h : MacLane.BaseProperties E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {S p : M} (f : BInternalBijection E (j S) p) (A : M) :
    ∃ B, ∀ y, E y B ↔ ∃ x z, E x A ∧ f.rel (j x) z ∧ E y z := by
  obtain ⟨D,hD⟩ := imageSet h j hj f A
  obtain ⟨B,hB⟩ := h.union D
  refine ⟨B,fun y => ?_⟩
  rw [hB y]
  constructor
  · rintro ⟨z,hz,hy⟩
    obtain ⟨x,hx,hr⟩ := (hD z).mp hz
    exact ⟨x,z,hx,hr,hy⟩
  · rintro ⟨x,z,hx,hr,hy⟩
    exact ⟨z,(hD z).mpr ⟨x,hx,hr⟩,hy⟩

/-- The three vertices are bounded by S because both incident edges
are elements of p. The cut need only test possible output edges in p. -/
private theorem compositionSet (h : MacLane.BaseProperties E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {S p : M} (hp : IsPowerSet E p S) (f : BInternalBijection E (j S) p)
    (A B : M) :
    ∃ C, ∀ c, E c C ↔
      ∃ a b u v w, E a A ∧ E b B ∧ f.rel (j a) u ∧ f.rel (j b) v ∧ f.rel (j c) w ∧
        ∃ x y z, FPair E x y u ∧ FPair E y z v ∧ FPair E x z w := by
  obtain ⟨L,hL⟩ := imageSet h j hj f A
  obtain ⟨R,hR⟩ := imageSet h j hj f B
  let P := fun w => ∃ u, E u L ∧ ∃ v, E v R ∧
    ∃ x, E x S ∧ ∃ y, E y S ∧ ∃ z, E z S ∧
      FPair E x y u ∧ FPair E y z v ∧ FPair E x z w
  have hd : BDef E (fun ρ : Fin 1 → M => P (ρ 0)) := by
    -- Slots are w, u, v, x, y, z.
    apply bdef_congr (bdef_ex (.constant L) (bdef_ex (.constant R)
      (bdef_ex (.constant S) (bdef_ex (.constant S) (bdef_ex (.constant S)
        (bdef_and (pairDef h (.var 3) (.var 4) (.var 1))
          (bdef_and (pairDef h (.var 4) (.var 5) (.var 2))
            (pairDef h (.var 3) (.var 5) (.var 0)))))))))
    intro ρ
    rfl
  obtain ⟨D,hD⟩ := cut h p P hd
  obtain ⟨C,hC⟩ := preimageSet h j hj f D
  refine ⟨C,fun c => ?_⟩
  rw [hC]
  constructor
  · rintro ⟨w,hw,hcw⟩
    obtain ⟨_,u,hL',v,hR',x,_,y,_,z,_,hu,hv,ht⟩ := (hD w).mp hw
    obtain ⟨a,ha,hau⟩ := (hL u).mp hL'
    obtain ⟨b,hb,hbv⟩ := (hR v).mp hR'
    exact ⟨a,b,u,v,w,ha,hb,hau,hbv,hcw,x,y,z,hu,hv,ht⟩
  · rintro ⟨a,b,u,v,w,ha,hb,hau,hbv,hcw,x,y,z,hu,hv,ht⟩
    have us := (hp u).mp (f.rel_right hau)
    have vs := (hp v).mp (f.rel_right hbv)
    refine ⟨w,(hD w).mpr ⟨f.rel_right hcw,u,(hL u).mpr ⟨a,ha,hau⟩,
      v,(hR v).mpr ⟨b,hb,hbv⟩,x,?_,y,?_,z,?_,hu,hv,ht⟩,hcw⟩
    · exact us x ((hu x).mpr (Or.inl rfl))
    · exact us y ((hu y).mpr (Or.inr rfl))
    · exact vs z ((hv z).mpr (Or.inr rfl))

/-- The two vertices of the tested pair live at the shifted level.
The images of these vertices under f live at the original level. -/
private theorem overlapSet (h : MacLane.BaseProperties E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {S p : M} (f : BInternalBijection E (j S) p) :
    ∃ J, ∀ x, E x J ↔ ∃ y a b, f.rel (j x) y ∧ FPair E a b y ∧
      ∃ u v, f.rel (j a) u ∧ f.rel (j b) v ∧ ∃ c, E c u ∧ E c v := by
  let P := fun t => ∃ a, E a (j S) ∧ ∃ b, E b (j S) ∧ ∃ u, E u p ∧ ∃ v, E v p ∧
    FPair E a b t ∧ f.rel a u ∧ f.rel b v ∧ ∃ c, E c u ∧ E c v
  have hd : BDef E (fun ρ : Fin 1 → M => P (ρ 0)) := by
    -- Slots are t, a, b, u, v, c. The last witness is bounded by u.
    apply bdef_congr (bdef_ex (.constant (j S)) (bdef_ex (.constant (j S))
      (bdef_ex (.constant p) (bdef_ex (.constant p)
        (bdef_and (pairDef h (.var 1) (.var 2) (.var 0))
          (bdef_and (bdef_rel_apply f.graph (.var 1) (.var 3))
            (bdef_and (bdef_rel_apply f.graph (.var 2) (.var 4))
              (bdef_ex (.var 3) (bdef_mem (.var 5) (.var 4))))))))))
    intro ρ
    rfl
  obtain ⟨D,hD⟩ := cut h (j p) P hd
  obtain ⟨J,hJ⟩ := preimageSet h j hj f (j.symm D)
  refine ⟨J,fun x => ?_⟩
  rw [hJ]
  constructor
  · rintro ⟨y,hy,hxy⟩
    have hdy := (hj y (j.symm D)).mpr hy
    rw [j.apply_symm_apply] at hdy
    obtain ⟨_,a',_,b',_,u,_,v,_,ht,hau,hbv,c,hcu,hcv⟩ := (hD (j y)).mp hdy
    obtain ⟨a,rfl⟩ := j.surjective a'
    obtain ⟨b,rfl⟩ := j.surjective b'
    exact ⟨y,a,b,hxy,(pairShift j hj a b y).mp ht,u,v,hau,hbv,c,hcu,hcv⟩
  · rintro ⟨y,a,b,hxy,ht,u,v,hau,hbv,c,hcu,hcv⟩
    refine ⟨y,?_,hxy⟩
    rw [← hj y (j.symm D),j.apply_symm_apply,hD]
    exact ⟨(hj y p).mpr (f.rel_right hxy),j a,f.rel_left hau,j b,f.rel_left hbv,
      u,f.rel_right hau,v,f.rel_right hbv,(pairShift j hj a b y).mpr ht,
      hau,hbv,c,hcu,hcv⟩

theorem seven (h : MacLane.BaseProperties E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {S p : M} (hp : IsPowerSet E p S) (f : BInternalBijection E (j S) p) :
    Seven E S (fun x y => f.rel (j x) y) where
  D := by
    intro x
    constructor
    · rintro ⟨y,hy⟩
      exact (hj x S).mp (f.rel_left hy)
    · intro hx
      have hx' := (hj x S).mpr hx
      exact ⟨(f.equiv ⟨j x,hx'⟩).val,hx',rfl⟩
  CD := fun _ y hy => (hp y).mp (f.rel_right hy)
  I := by
    rintro a b c d ⟨ha,ea⟩ ⟨hc,ec⟩
    constructor
    · rintro rfl
      exact ea.symm.trans ec
    · intro e
      have ef : f.equiv ⟨j a,ha⟩ = f.equiv ⟨j c,hc⟩ :=
        Subtype.ext (ea.trans (e.trans ec.symm))
      exact j.injective (congrArg Subtype.val (f.equiv.injective ef))
  Surj := by
    intro y hy
    obtain ⟨x,hx⟩ := f.equiv.surjective ⟨y,(hp y).mpr hy⟩
    refine ⟨j.symm x.val,?_⟩
    change f.rel (j (j.symm x.val)) y
    rw [j.apply_symm_apply]
    exact ⟨x.property,congrArg Subtype.val hx⟩
  U := fun A _ => unionSet h j hj f A
  UC := fun A B _ _ => compositionSet h j hj hp f A B
  UIRS := overlapSet h j hj f

end ScottExpansion

/-- The expansion preserves the entire original membership structure. -/
theorem seven_of_scott {M : Type} {E : M → M → Prop}
    (h : MacLane.BaseProperties E) (j : M ≃ M)
    (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (hs : ScottShift h.pair (MacLane.LowerRank E) j) :
    ∃ (S : M) (F : M → M → Prop), Seven E S F := by
  obtain ⟨κ,S,p,hS,_,hp,hκ⟩ := hs
  obtain ⟨g,hg⟩ := ((hκ.2 (j S)).mp ((hj S κ).mpr hS)).1
  let f := BoundedBoffa.codedToInternal h.pair h.ext hg
  exact ⟨S,fun x y => f.rel (j x) y,ScottExpansion.seven h j hj hp f⟩

theorem macF_of_boffa (h : Ground.Consistent MacLane.boffa) :
    Ground.Consistent MacF := by
  obtain ⟨M,_,E,hb,j,hj,hs⟩ :=
    MacLane.boffa_iff.mp (MacLane.source_consistency_iff.mp h)
  obtain ⟨S,F,hf⟩ := seven_of_scott hb j hj hs
  exact macF_iff.mpr ⟨M,E,S,F,hb,hf⟩

end ExactMac
