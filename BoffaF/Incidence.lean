import BoffaF.Definitions

/-!
# The first two levels suffice for the seven F axioms

For an NF model N the maps e₀ and e₁ represent its objects as points of
S and as internal subsets of S. The incidence hypothesis relates those
two presentations. Neither map needs to have a graph inside M.
-/

namespace BoffaF

open StrictHomogeneity
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa

variable {A M : Type}

def graph (e₀ e₁ : A → M) (x y : M) : Prop :=
  ∃ a, x = e₀ a ∧ y = e₁ a

theorem of_incidence
    (N : FiveAxiomBasis.Basis A) (E : M → M → Prop) (S : M) (e₀ e₁ : A → M)
    (hex : Extensional N.mem) (hinj : Function.Injective e₀)
    (hs : ∀ z, E z S ↔ ∃ a, z = e₀ a)
    (hmem : ∀ z a, E z (e₁ a) ↔ ∃ b, N.mem b a ∧ z = e₀ b)
    (hall : ∀ y, Sub E y S → ∃ a, y = e₁ a)
    (he : Extensional E) (hp : HasPairs E) (hu : HasUnions E)
    (hw : HasPowerSets E) (hsep : BoundedSeparation E)
    (ha : ∀ x, E x S ↔ ∀ y, E y x ↔ y = x) :
    Model M E S (graph e₀ e₁) := by
  have inc : ∀ x a, E (e₀ x) (e₁ a) ↔ N.mem x a := by
    intro x a
    constructor
    · intro hx
      obtain ⟨b,hb,hxb⟩ := (hmem _ _).mp hx
      exact (hinj hxb).symm ▸ hb
    · intro hx
      exact (hmem _ _).mpr ⟨x,hx,rfl⟩
  have inj₁ : Function.Injective e₁ := by
    intro a b hab
    apply hex
    intro z
    exact (inc z a).symm.trans (by rw [hab]; exact inc z b)
  have pairs : ∀ x y r, Pair E (e₀ x) (e₀ y) (e₁ r) ↔
      ∀ z, N.mem z r ↔ z = x ∨ z = y := by
    intro x y r
    constructor
    · intro h z
      rw [← inc z r,h (e₀ z),hinj.eq_iff,hinj.eq_iff]
    · intro h z
      constructor
      · intro hz
        obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hz
        exact Or.imp (congrArg e₀) (congrArg e₀) ((h q).mp hq)
      · rintro (rfl | rfl)
        · exact (inc x r).mpr ((h x).mpr (Or.inl rfl))
        · exact (inc y r).mpr ((h y).mpr (Or.inr rfl))
  refine ⟨he,hp,hu,hw,hsep,⟨e₀ N.interRel,(hs _).mpr ⟨N.interRel,rfl⟩⟩,ha,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨y,a,hx,_⟩
      exact (hs x).mpr ⟨a,hx⟩
    · intro hx
      obtain ⟨a,rfl⟩ := (hs _).mp hx
      exact ⟨e₁ a,a,rfl,rfl⟩
  · rintro x y ⟨a,rfl,rfl⟩ z hz
    obtain ⟨b,_,hb⟩ := (hmem _ _).mp hz
    exact (hs z).mpr ⟨b,hb⟩
  · rintro a b c d ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨fun h => congrArg e₁ (hinj h), fun h => congrArg e₀ (inj₁ h)⟩
  · intro y hy
    obtain ⟨a,hya⟩ := hall y hy
    exact ⟨e₀ a,a,rfl,hya⟩
  · intro a hsub
    obtain ⟨A',rfl⟩ := hall a hsub
    refine ⟨e₁ (N.sUnion A'),fun y => ?_⟩
    constructor
    · intro hy
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hy
      obtain ⟨k,hk,hqk⟩ := (N.mem_sUnion A' q).mp hq
      exact ⟨e₀ k,e₁ k,(inc _ _).mpr hk,⟨k,rfl,rfl⟩,(inc _ _).mpr hqk⟩
    · rintro ⟨x,z,hx,⟨k,rfl,rfl⟩,hy⟩
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hy
      exact (inc _ _).mpr ((N.mem_sUnion A' q).mpr ⟨k,(inc _ _).mp hx,hq⟩)
  · intro a b hsa hsb
    obtain ⟨R,rfl⟩ := hall a hsa
    obtain ⟨T,rfl⟩ := hall b hsb
    refine ⟨e₁ (N.ucomp R T),fun c => ?_⟩
    constructor
    · intro hc
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hc
      obtain ⟨x,y,z,r,s,hxz,hr,ht,hxy,hyz⟩ := (N.mem_ucomp R T q).mp hq
      exact ⟨e₀ r,e₀ s,e₁ r,e₁ s,e₁ q,(inc _ _).mpr hr,(inc _ _).mpr ht,
        ⟨r,rfl,rfl⟩,⟨s,rfl,rfl⟩,⟨q,rfl,rfl⟩,e₀ x,e₀ y,e₀ z,
        (pairs _ _ _).mpr hxy,(pairs _ _ _).mpr hyz,(pairs _ _ _).mpr hxz⟩
    · rintro ⟨a,b,u,v,w,hr,ht,⟨r,rfl,rfl⟩,⟨s,rfl,rfl⟩,
        ⟨q,rfl,rfl⟩,x,y,z,hxy,hyz,hxz⟩
      obtain ⟨i,_,rfl⟩ := (hmem x r).mp ((hxy x).mpr (Or.inl rfl))
      obtain ⟨j,_,rfl⟩ := (hmem y r).mp ((hxy y).mpr (Or.inr rfl))
      obtain ⟨k,_,rfl⟩ := (hmem z s).mp ((hyz z).mpr (Or.inr rfl))
      exact (inc _ _).mpr ((N.mem_ucomp R T q).mpr
        ⟨i,j,k,r,s,(pairs _ _ _).mp hxz,(inc _ _).mp hr,(inc _ _).mp ht,
          (pairs _ _ _).mp hxy,(pairs _ _ _).mp hyz⟩)
  · refine ⟨e₁ N.interRel,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hx
      obtain ⟨a,b,c,hpair,hca,hcb⟩ := (N.mem_interRel q).mp hq
      exact ⟨e₁ q,e₀ a,e₀ b,⟨q,rfl,rfl⟩,(pairs _ _ _).mpr hpair,
        e₁ a,e₁ b,⟨a,rfl,rfl⟩,⟨b,rfl,rfl⟩,e₀ c,
        (inc _ _).mpr hca,(inc _ _).mpr hcb⟩
    · rintro ⟨y,a,b,⟨q,rfl,rfl⟩,hpair,u,v,⟨i,rfl,rfl⟩,⟨j,rfl,rfl⟩,
        c,hca,hcb⟩
      obtain ⟨k,hki,rfl⟩ := (hmem _ _).mp hca
      exact (inc _ _).mpr ((N.mem_interRel q).mpr
        ⟨i,j,k,(pairs _ _ _).mp hpair,hki,(inc _ _).mp hcb⟩)

end BoffaF
