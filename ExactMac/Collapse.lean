import BoffaF.Definitions

/-!
# The collapse common to the Mac and ZF expansions

This adapts BoffaF.Forward to a universe-polymorphic relation. Only the
seven external clauses, extensionality, pairing and the complement of an
intersection inside S occur in the hypotheses. S has no atom condition.
-/

namespace ExactMac

universe u
variable {M : Type u}

def FSubset (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x a → E x b

def FPair (E : M → M → Prop) (a b p : M) : Prop :=
  ∀ x, E x p ↔ x = a ∨ x = b

/-- The relation F is external. All subset tests range over the
ambient first-order structure. -/
structure Seven (E : M → M → Prop) (S : M) (F : M → M → Prop) : Prop where
  D : ∀ x, (∃ y, F x y) ↔ E x S
  CD : ∀ x y, F x y → FSubset E y S
  I : ∀ a b c d, F a b → F c d → (a = c ↔ b = d)
  Surj : ∀ y, FSubset E y S → ∃ x, F x y
  U : ∀ a, FSubset E a S → ∃ b, ∀ y, E y b ↔ ∃ x z, E x a ∧ F x z ∧ E y z
  UC : ∀ A B, FSubset E A S → FSubset E B S → ∃ C, ∀ c, E c C ↔
    ∃ a b u v w, E a A ∧ E b B ∧ F a u ∧ F b v ∧ F c w ∧
      ∃ x y z, FPair E x y u ∧ FPair E y z v ∧ FPair E x z w
  UIRS : ∃ J, ∀ x, E x J ↔ ∃ y a b, F x y ∧ FPair E a b y ∧
    ∃ u v, F a u ∧ F b v ∧ ∃ c, E c u ∧ E c v

/-- S itself is an internal subset of S and therefore has a preimage. -/
theorem Seven.inhabited {E : M → M → Prop} {S : M} {F : M → M → Prop}
    (h : Seven E S F) : ∃ x, E x S := by
  obtain ⟨x,hx⟩ := h.Surj S (fun _ hz => hz)
  exact ⟨x,(h.D x).mp ⟨S,hx⟩⟩

structure Collapse (E : M → M → Prop) (S : M) (F : M → M → Prop) : Prop
    extends Seven E S F where
  ext : ∀ a b, (∀ z, E z a ↔ E z b) → a = b
  pair : ∀ a b, ∃ p, FPair E a b p
  cut : ∀ a b, ∃ c, ∀ z, E z c ↔ E z S ∧ ¬ (E z a ∧ E z b)

namespace Collapse

abbrev Domain (E : M → M → Prop) (S : M) := {x : M // E x S}

variable {E : M → M → Prop} {S : M} {F : M → M → Prop} (H : Collapse E S F)

noncomputable def value (x : Domain E S) : M :=
  Classical.choose ((H.D x.val).mpr x.property)

theorem value_spec (x : Domain E S) : F x.val (H.value x) :=
  Classical.choose_spec ((H.D x.val).mpr x.property)

theorem value_unique (x : Domain E S) {a : M} (ha : F x.val a) :
    H.value x = a :=
  (H.I _ _ _ _ (H.value_spec x) ha).mp rfl

theorem value_sub (x : Domain E S) : FSubset E (H.value x) S :=
  H.CD _ _ (H.value_spec x)

theorem represent {a : M} (ha : FSubset E a S) : ∃ x : Domain E S, H.value x = a := by
  obtain ⟨x,hx⟩ := H.Surj a ha
  let p : Domain E S := ⟨x, (H.D x).mp ⟨a,hx⟩⟩
  exact ⟨p,H.value_unique p hx⟩

def rel (x y : Domain E S) : Prop := E x.val (H.value y)

theorem rel_ext : ∀ a b, (∀ z, H.rel z a ↔ H.rel z b) → a = b := by
  intro a b hab
  apply Subtype.ext
  apply (H.I _ _ _ _ (H.value_spec a) (H.value_spec b)).mpr
  apply H.ext
  intro z
  constructor
  · intro hz
    exact (hab ⟨z,H.value_sub a z hz⟩).mp hz
  · intro hz
    exact (hab ⟨z,H.value_sub b z hz⟩).mpr hz

/-- An internal unordered pair in an F-value represents exactly the
corresponding unordered pair in the collapsed membership structure. -/
theorem pair_iff (x y r : Domain E S) :
    FPair E x.val y.val (H.value r) ↔
      ∀ z : Domain E S, H.rel z r ↔ z = x ∨ z = y := by
  constructor
  · intro hp z
    constructor
    · intro hz
      exact Or.imp (fun h => Subtype.ext h) (fun h => Subtype.ext h) ((hp z.val).mp hz)
    · rintro (rfl | rfl)
      · exact (hp _).mpr (Or.inl rfl)
      · exact (hp _).mpr (Or.inr rfl)
  · intro hp z
    constructor
    · intro hz
      let p : Domain E S := ⟨z,H.value_sub r z hz⟩
      exact Or.imp (fun h => congrArg Subtype.val h)
        (fun h => congrArg Subtype.val h) ((hp p).mp hz)
    · rintro (rfl | rfl)
      · exact (hp x).mpr (Or.inl rfl)
      · exact (hp y).mpr (Or.inr rfl)

theorem stroke_exists (A B : Domain E S) :
    ∃ C : Domain E S, ∀ y, H.rel y C ↔ ¬ (H.rel y A ∧ H.rel y B) := by
  obtain ⟨c,hc⟩ := H.cut (H.value A) (H.value B)
  have cs : FSubset E c S := fun z hz => ((hc z).mp hz).1
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun y => ?_⟩
  unfold rel
  rw [hC,hc y.val]
  exact and_iff_right y.property

theorem singleton_exists (A : Domain E S) :
    ∃ C : Domain E S, ∀ y, H.rel y C ↔ y = A := by
  obtain ⟨c,hc⟩ := H.pair A.val A.val
  have cs : FSubset E c S := by
    intro z hz
    have h : z = A.val := ((hc z).mp hz).elim id id
    exact h.symm ▸ A.property
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun y => ?_⟩
  have hpair : FPair E A.val A.val (H.value C) := by
    rw [hC]
    exact hc
  exact ((H.pair_iff A A C).mp hpair y).trans (iff_of_eq (or_self _))

theorem union_exists (A : Domain E S) :
    ∃ C : Domain E S, ∀ y, H.rel y C ↔
      ∃ k : Domain E S, H.rel k A ∧ H.rel y k := by
  obtain ⟨c,hc⟩ := H.U _ (H.value_sub A)
  have cs : FSubset E c S := by
    intro y hy
    obtain ⟨x,z,_,hxz,hyz⟩ := (hc y).mp hy
    exact H.CD x z hxz y hyz
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun y => ?_⟩
  change E y.val (H.value C) ↔ _
  rw [hC,hc y.val]
  constructor
  · rintro ⟨x,z,hx,hxz,hyz⟩
    let k : Domain E S := ⟨x,H.value_sub A x hx⟩
    refine ⟨k,hx,?_⟩
    unfold rel
    rw [H.value_unique k hxz]
    exact hyz
  · rintro ⟨k,hk,hy⟩
    exact ⟨k.val,H.value k,hk,H.value_spec k,hy⟩

theorem composition_exists (A B : Domain E S) :
    ∃ C : Domain E S, ∀ t, H.rel t C ↔
      ∃ x y z r s : Domain E S,
        (∀ q, H.rel q t ↔ q = x ∨ q = z) ∧
        H.rel r A ∧ H.rel s B ∧
        (∀ q, H.rel q r ↔ q = x ∨ q = y) ∧
        (∀ q, H.rel q s ↔ q = y ∨ q = z) := by
  obtain ⟨c,hc⟩ := H.UC _ _ (H.value_sub A) (H.value_sub B)
  have cs : FSubset E c S := by
    intro t ht
    obtain ⟨a,b,u,v,w,_,_,_,_,htw,_⟩ := (hc t).mp ht
    exact (H.D t).mp ⟨w,htw⟩
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun t => ?_⟩
  change E t.val (H.value C) ↔ _
  rw [hC,hc t.val]
  constructor
  · rintro ⟨a,b,u,v,w,ha,hb,hau,hbv,htw,x,y,z,hu,hv,hw⟩
    let r : Domain E S := ⟨a,H.value_sub A a ha⟩
    let s : Domain E S := ⟨b,H.value_sub B b hb⟩
    let X : Domain E S := ⟨x,H.CD _ _ hau x ((hu x).mpr (Or.inl rfl))⟩
    let Y : Domain E S := ⟨y,H.CD _ _ hau y ((hu y).mpr (Or.inr rfl))⟩
    let Z : Domain E S := ⟨z,H.CD _ _ hbv z ((hv z).mpr (Or.inr rfl))⟩
    refine ⟨X,Y,Z,r,s,(H.pair_iff X Z t).mp ?_,ha,hb,
      (H.pair_iff X Y r).mp ?_,(H.pair_iff Y Z s).mp ?_⟩
    · rw [H.value_unique t htw]
      exact hw
    · rw [H.value_unique r hau]
      exact hu
    · rw [H.value_unique s hbv]
      exact hv
  · rintro ⟨x,y,z,r,s,ht,hr,hs,hpr,hps⟩
    exact ⟨r.val,s.val,H.value r,H.value s,H.value t,hr,hs,
      H.value_spec r,H.value_spec s,H.value_spec t,x.val,y.val,z.val,
      (H.pair_iff x y r).mpr hpr,(H.pair_iff y z s).mpr hps,
      (H.pair_iff x z t).mpr ht⟩

theorem intersection_relation_exists :
    ∃ J : Domain E S, ∀ t, H.rel t J ↔
      ∃ a b c : Domain E S, (∀ q, H.rel q t ↔ q = a ∨ q = b) ∧
        H.rel c a ∧ H.rel c b := by
  obtain ⟨j,hj⟩ := H.UIRS
  have js : FSubset E j S := by
    intro t ht
    obtain ⟨y,a,b,hty,_⟩ := (hj t).mp ht
    exact (H.D t).mp ⟨y,hty⟩
  obtain ⟨J,hJ⟩ := H.represent js
  refine ⟨J,fun t => ?_⟩
  change E t.val (H.value J) ↔ _
  rw [hJ,hj t.val]
  constructor
  · rintro ⟨y,a,b,hty,hpair,u,v,hau,hbv,c,hcu,hcv⟩
    let A : Domain E S := ⟨a,(H.D a).mp ⟨u,hau⟩⟩
    let B : Domain E S := ⟨b,(H.D b).mp ⟨v,hbv⟩⟩
    let C : Domain E S := ⟨c,H.CD _ _ hau c hcu⟩
    refine ⟨A,B,C,(H.pair_iff A B t).mp ?_,?_,?_⟩
    · rw [H.value_unique t hty]
      exact hpair
    · unfold rel
      rw [H.value_unique A hau]
      exact hcu
    · unfold rel
      rw [H.value_unique B hbv]
      exact hcv
  · rintro ⟨a,b,c,hp,ha,hb⟩
    exact ⟨H.value t,a.val,b.val,H.value_spec t,(H.pair_iff a b t).mpr hp,
      H.value a,H.value b,H.value_spec a,H.value_spec b,c.val,ha,hb⟩

/-- The five operations are selected externally from the existence proofs. -/
noncomputable def basis : FiveAxiomBasis.Basis (Domain E S) where
  mem := H.rel
  stroke := fun A B => Classical.choose (H.stroke_exists A B)
  mem_stroke := fun A B => Classical.choose_spec (H.stroke_exists A B)
  singleton := fun A => Classical.choose (H.singleton_exists A)
  mem_singleton := fun A => Classical.choose_spec (H.singleton_exists A)
  sUnion := fun A => Classical.choose (H.union_exists A)
  mem_sUnion := fun A => Classical.choose_spec (H.union_exists A)
  ucomp := fun A B => Classical.choose (H.composition_exists A B)
  mem_ucomp := fun A B => Classical.choose_spec (H.composition_exists A B)
  interRel := Classical.choose H.intersection_relation_exists
  mem_interRel := Classical.choose_spec H.intersection_relation_exists

end Collapse
end ExactMac
