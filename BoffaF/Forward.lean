import BoffaF.Definitions

/-!
# The collapse of a Boffa_F model

Elements of S form the domain. The membership test on this domain is
x ∈ F(y), using the unique external value of F. The one invocation of
bounded Separation below uses two ordinary set parameters. In particular,
it does not require the graph of F to be a set of the ambient model.
-/

namespace BoffaF
open StrictHomogeneity
open StrictHomogeneity.BoundedBoffa

abbrev Point {M : Type} (E : M → M → Prop) (S : M) := {x : M // E x S}

namespace Model

variable {M : Type} {E : M → M → Prop} {S : M} {F : M → M → Prop}
variable (H : Model M E S F)

noncomputable def value (x : Point E S) : M :=
  Classical.choose ((H.D x.val).mpr x.property)

theorem value_spec (x : Point E S) : F x.val (H.value x) :=
  Classical.choose_spec ((H.D x.val).mpr x.property)

theorem value_unique (x : Point E S) {a : M} (ha : F x.val a) :
    H.value x = a :=
  (H.I _ _ _ _ (H.value_spec x) ha).mp rfl

theorem value_sub (x : Point E S) : Sub E (H.value x) S :=
  H.CD _ _ (H.value_spec x)

theorem represent {a : M} (ha : Sub E a S) : ∃ x : Point E S, H.value x = a := by
  obtain ⟨x,hx⟩ := H.Surj a ha
  let p : Point E S := ⟨x, (H.D x).mp ⟨a,hx⟩⟩
  exact ⟨p,H.value_unique p hx⟩

def rel (x y : Point E S) : Prop := E x.val (H.value y)

theorem rel_ext : Extensional H.rel := by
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
theorem pair_iff (x y r : Point E S) :
    Pair E x.val y.val (H.value r) ↔
      ∀ z : Point E S, H.rel z r ↔ z = x ∨ z = y := by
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
      let p : Point E S := ⟨z,H.value_sub r z hz⟩
      exact Or.imp (fun h => congrArg Subtype.val h)
        (fun h => congrArg Subtype.val h) ((hp p).mp hz)
    · rintro (rfl | rfl)
      · exact (hp x).mpr (Or.inl rfl)
      · exact (hp y).mpr (Or.inr rfl)

theorem stroke_exists (A B : Point E S) :
    ∃ C : Point E S, ∀ y, H.rel y C ↔ ¬ (H.rel y A ∧ H.rel y B) := by
  letI : Nonempty M := ⟨S⟩
  have hb : BDef E (fun v : Fin 1 → M =>
      ¬ (E (v 0) (H.value A) ∧ E (v 0) (H.value B))) :=
    bdef_not (bdef_and
      (bdef_mem (E := E) (n := 1) (.var 0) (.constant (H.value A)))
      (bdef_mem (E := E) (n := 1) (.var 0) (.constant (H.value B))))
  obtain ⟨φ,hd,hφ⟩ := hb
  obtain ⟨c,hc⟩ := paramSeparation H.sep φ S hd
  have cs : Sub E c S := fun z hz => ((hc z).mp hz).1
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun y => ?_⟩
  unfold rel
  rw [hC,hc y.val,hφ ![y.val]]
  exact and_iff_right y.property

theorem singleton_exists (A : Point E S) :
    ∃ C : Point E S, ∀ y, H.rel y C ↔ y = A := by
  obtain ⟨c,hc⟩ := H.pair A.val A.val
  have cs : Sub E c S := by
    intro z hz
    have h : z = A.val := ((hc z).mp hz).elim id id
    exact h.symm ▸ A.property
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun y => ?_⟩
  have hpair : Pair E A.val A.val (H.value C) := by
    rw [hC]
    exact hc
  exact ((H.pair_iff A A C).mp hpair y).trans (iff_of_eq (or_self _))

theorem union_exists (A : Point E S) :
    ∃ C : Point E S, ∀ y, H.rel y C ↔
      ∃ k : Point E S, H.rel k A ∧ H.rel y k := by
  obtain ⟨c,hc⟩ := H.U _ (H.value_sub A)
  have cs : Sub E c S := by
    intro y hy
    obtain ⟨x,z,_,hxz,hyz⟩ := (hc y).mp hy
    exact H.CD x z hxz y hyz
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun y => ?_⟩
  change E y.val (H.value C) ↔ _
  rw [hC,hc y.val]
  constructor
  · rintro ⟨x,z,hx,hxz,hyz⟩
    let k : Point E S := ⟨x,H.value_sub A x hx⟩
    refine ⟨k,hx,?_⟩
    unfold rel
    rw [H.value_unique k hxz]
    exact hyz
  · rintro ⟨k,hk,hy⟩
    exact ⟨k.val,H.value k,hk,H.value_spec k,hy⟩

theorem composition_exists (A B : Point E S) :
    ∃ C : Point E S, ∀ t, H.rel t C ↔
      ∃ x y z r s : Point E S,
        (∀ q, H.rel q t ↔ q = x ∨ q = z) ∧
        H.rel r A ∧ H.rel s B ∧
        (∀ q, H.rel q r ↔ q = x ∨ q = y) ∧
        (∀ q, H.rel q s ↔ q = y ∨ q = z) := by
  obtain ⟨c,hc⟩ := H.UC _ _ (H.value_sub A) (H.value_sub B)
  have cs : Sub E c S := by
    intro t ht
    obtain ⟨a,b,u,v,w,_,_,_,_,htw,_⟩ := (hc t).mp ht
    exact (H.D t).mp ⟨w,htw⟩
  obtain ⟨C,hC⟩ := H.represent cs
  refine ⟨C,fun t => ?_⟩
  change E t.val (H.value C) ↔ _
  rw [hC,hc t.val]
  constructor
  · rintro ⟨a,b,u,v,w,ha,hb,hau,hbv,htw,x,y,z,hu,hv,hw⟩
    let r : Point E S := ⟨a,H.value_sub A a ha⟩
    let s : Point E S := ⟨b,H.value_sub B b hb⟩
    let X : Point E S := ⟨x,H.CD _ _ hau x ((hu x).mpr (Or.inl rfl))⟩
    let Y : Point E S := ⟨y,H.CD _ _ hau y ((hu y).mpr (Or.inr rfl))⟩
    let Z : Point E S := ⟨z,H.CD _ _ hbv z ((hv z).mpr (Or.inr rfl))⟩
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
    ∃ J : Point E S, ∀ t, H.rel t J ↔
      ∃ a b c : Point E S, (∀ q, H.rel q t ↔ q = a ∨ q = b) ∧
        H.rel c a ∧ H.rel c b := by
  obtain ⟨j,hj⟩ := H.UIRS
  have js : Sub E j S := by
    intro t ht
    obtain ⟨y,a,b,hty,_⟩ := (hj t).mp ht
    exact (H.D t).mp ⟨y,hty⟩
  obtain ⟨J,hJ⟩ := H.represent js
  refine ⟨J,fun t => ?_⟩
  change E t.val (H.value J) ↔ _
  rw [hJ,hj t.val]
  constructor
  · rintro ⟨y,a,b,hty,hpair,u,v,hau,hbv,c,hcu,hcv⟩
    let A : Point E S := ⟨a,(H.D a).mp ⟨u,hau⟩⟩
    let B : Point E S := ⟨b,(H.D b).mp ⟨v,hbv⟩⟩
    let C : Point E S := ⟨c,H.CD _ _ hau c hcu⟩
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
noncomputable def basis : FiveAxiomBasis.Basis (Point E S) where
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

/-- Full comprehension for each forward-stratified formula, with parameters
in the remaining slots, by Al-Johar's direct unordered compiler. -/
theorem comprehension (ty : Nat → Nat) (k i : Nat) (hi : i < k + 2)
    (φ : DirectCompiler.Formula) (p : Nat → Point E S)
    (hvars : DirectCompiler.VarsLt (k + 2) φ)
    (hty : DirectStratification.ForwardStratified ty φ) :
    ∃ A : Point E S, ∀ a, H.rel a A ↔
      DirectCompiler.Eval H.basis φ (DirectCompiler.Update p i a) :=
  DirectStratification.direct_comprehension_from_forward_stratification
    H.basis (fun x y _ h => H.rel_ext x y h) ty k i hi φ p hvars hty

end Model

theorem nf_of_boffaF : HasBoffaF → HasNF := by
  rintro ⟨M,E,S,F,H⟩
  exact ⟨Point E S,H.basis,H.rel_ext⟩

end BoffaF
