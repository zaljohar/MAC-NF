import DirectUnorderedCore

/-!
# Tagged unordered coordinates

This file turns the symmetric unordered calculus into a typed/directed one by
attaching a distinct non-singleton marker to every syntactic coordinate.
No ordered pair is introduced.
-/

universe u

namespace DirectTags

open FiveAxiomBasis
open DirectUnorderedCore

variable {α : Type u} (M : Basis α)

/-! ## Coordinate markers -/

/-- A non-singleton marker unique to coordinate `i`.
    `{tower 0, tower (i+1)}` is always an exact doubleton. -/
def Marker (i : Nat) : α :=
  UPair M (SingletonTower M 0) (SingletonTower M (i + 1))

 theorem marker_endpoints_ne (i : Nat) :
    SingletonTower M 0 ≠ SingletonTower M (i + 1) := by
  exact tower_zero_ne_succ M i

 theorem marker_two (hExt : NonemptyExtensional M) (i : Nat) :
    M.mem (Marker M i) (FregeTwo M) := by
  rw [Marker, mem_fregeTwo_upair_iff M hExt]
  exact marker_endpoints_ne M i

 theorem marker_not_one (hExt : NonemptyExtensional M) (i : Nat) :
    ¬ M.mem (Marker M i) (FregeOne M) := by
  intro hOne
  exact fregeOne_fregeTwo_disjoint M hExt hOne (marker_two M hExt i)

 theorem marker_ne_singleton (hExt : NonemptyExtensional M) (i : Nat) (a : α) :
    Marker M i ≠ M.singleton a := by
  intro h
  apply marker_not_one M hExt i
  rw [h]
  exact (mem_fregeOne M hExt (M.singleton a)).mpr ⟨a, rfl⟩

 theorem marker_injective (hExt : NonemptyExtensional M) {i j : Nat}
    (h : Marker M i = Marker M j) : i = j := by
  rw [Marker, Marker, upair_eq_upair_iff M hExt] at h
  rcases h with h | h
  · have hij : i + 1 = j + 1 := tower_injective M h.2
    exact Nat.add_right_cancel hij
  · exact False.elim (tower_zero_ne_succ M j h.1)

 theorem marker_ne (hExt : NonemptyExtensional M) {i j : Nat} (hij : i ≠ j) :
    Marker M i ≠ Marker M j := by
  intro h
  exact hij (marker_injective M hExt h)

/-! ## Tagged normalized values -/

/-- The tag of a normalized value `z` in syntactic coordinate `i`. -/
def TagVal (i : Nat) (z : α) : α :=
  UPair M (Marker M i) (M.singleton z)

 theorem tagVal_two (hExt : NonemptyExtensional M) (i : Nat) (z : α) :
    M.mem (TagVal M i z) (FregeTwo M) := by
  rw [TagVal, mem_fregeTwo_upair_iff M hExt]
  exact marker_ne_singleton M hExt i z

 theorem tagVal_eq_iff (hExt : NonemptyExtensional M)
    (i j : Nat) (z w : α) :
    TagVal M i z = TagVal M j w ↔ i = j ∧ z = w := by
  rw [TagVal, TagVal, upair_eq_upair_iff M hExt]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨marker_injective M hExt h.1,
        singleton_injective_basic M h.2⟩
    · exact False.elim (marker_ne_singleton M hExt i w h.1)
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨rfl, rfl⟩

 theorem tagVal_ne_of_index_ne (hExt : NonemptyExtensional M)
    {i j : Nat} (hij : i ≠ j) (z w : α) :
    TagVal M i z ≠ TagVal M j w := by
  intro h
  exact hij ((tagVal_eq_iff M hExt i j z w).mp h |>.1)

/-- All `k`-fold singleton normal forms. -/
def NormSet (k : Nat) : α := SingletonIterSet M k (Univ M)

@[simp] theorem mem_normSet (hExt : NonemptyExtensional M) (k : Nat) (y : α) :
    M.mem y (NormSet M k) ↔ ∃ a, y = IterSingleton M k a := by
  rw [NormSet, mem_singletonIterSet M hExt]
  constructor
  · rintro ⟨a, -, hy⟩
    exact ⟨a, hy⟩
  · rintro ⟨a, hy⟩
    exact ⟨a, mem_univ M a, hy⟩

theorem normSet_succ_one (hExt : NonemptyExtensional M)
    (k : Nat) {y : α} (hy : M.mem y (NormSet M (k + 1))) :
    M.mem y (FregeOne M) := by
  rcases (mem_normSet M hExt (k + 1) y).mp hy with ⟨a, rfl⟩
  exact iterSingleton_succ_mem_fregeOne M hExt k a

/-- Normalized/tagged value of an original object `a`. -/
def NormTag (h : Nat → Nat) (i : Nat) (a : α) : α :=
  TagVal M i (IterSingleton M (h i) a)

theorem normTag_eq_iff (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i j : Nat) (a b : α) :
    NormTag M h i a = NormTag M h j b ↔ i = j ∧ a = b := by
  rw [NormTag, NormTag, tagVal_eq_iff M hExt]
  constructor
  · rintro ⟨hij, hnorm⟩
    subst j
    exact ⟨rfl, iterSingleton_injective M (h i) hnorm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Set of all legal tagged values in coordinate `i`. -/
def TagDomain (h : Nat → Nat) (i : Nat) : α :=
  DerivedUProduct M
    (M.singleton (Marker M i))
    (NormSet M (h i + 1))

@[simp] theorem mem_tagDomain (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (y : α) :
    M.mem y (TagDomain M h i) ↔
      ∃ a, y = NormTag M h i a := by
  rw [TagDomain, mem_derivedUProduct M hExt]
  constructor
  · rintro ⟨p, q, hp, hq, hy⟩
    have hpMarker : p = Marker M i :=
      (M.mem_singleton (Marker M i) p).mp hp
    rcases (mem_normSet M hExt (h i + 1) q).mp hq with ⟨a, hqa⟩
    refine ⟨a, ?_⟩
    rw [hy, hpMarker, hqa, NormTag, TagVal]
    rfl
  · rintro ⟨a, rfl⟩
    refine ⟨Marker M i, IterSingleton M (h i + 1) a, ?_, ?_, ?_⟩
    · exact (M.mem_singleton (Marker M i) (Marker M i)).mpr rfl
    · exact (mem_normSet M hExt (h i + 1) _).mpr ⟨a, rfl⟩
    · rw [NormTag, TagVal, IterSingleton]

 theorem normTag_mem_domain (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (a : α) :
    M.mem (NormTag M h i a) (TagDomain M h i) :=
  (mem_tagDomain M hExt h i _).mpr ⟨a, rfl⟩

 theorem tagDomain_two (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) {y : α}
    (hy : M.mem y (TagDomain M h i)) :
    M.mem y (FregeTwo M) := by
  rcases (mem_tagDomain M hExt h i y).mp hy with ⟨a, rfl⟩
  exact tagVal_two M hExt i (IterSingleton M (h i) a)

 theorem tagDomains_disjoint (hExt : NonemptyExtensional M)
    (h : Nat → Nat) {i j : Nat} (hij : i ≠ j) {y : α}
    (hi : M.mem y (TagDomain M h i)) (hj : M.mem y (TagDomain M h j)) : False := by
  rcases (mem_tagDomain M hExt h i y).mp hi with ⟨a, hya⟩
  rcases (mem_tagDomain M hExt h j y).mp hj with ⟨b, hyb⟩
  have hEq : NormTag M h i a = NormTag M h j b := hya.symm.trans hyb
  exact hij ((tagVal_eq_iff M hExt i j
    (IterSingleton M (h i) a) (IterSingleton M (h j) b)).mp hEq |>.1)

/-! ## Equality as intersection of differently tagged values -/

 theorem intersects_tagVals_of_ne (hExt : NonemptyExtensional M)
    {i j : Nat} (hij : i ≠ j) (z w : α) :
    Intersects M (TagVal M i z) (TagVal M j w) ↔ z = w := by
  constructor
  · rintro ⟨x, hxi, hxj⟩
    rw [TagVal, mem_upair] at hxi hxj
    rcases hxi with hmi | hzi <;> rcases hxj with hmj | hwj
    · exact False.elim (hij (marker_injective M hExt (hmi.symm.trans hmj)))
    · exact False.elim
        (marker_ne_singleton M hExt i w (hmi.symm.trans hwj))
    · exact False.elim
        (marker_ne_singleton M hExt j z (hmj.symm.trans hzi))
    · have hSingles : M.singleton z = M.singleton w := hzi.symm.trans hwj
      exact singleton_injective_basic M hSingles
  · intro hzw
    subst w
    exact ⟨M.singleton z,
      (mem_upair M (Marker M i) (M.singleton z) (M.singleton z)).mpr (Or.inr rfl),
      (mem_upair M (Marker M j) (M.singleton z) (M.singleton z)).mpr (Or.inr rfl)⟩

/-- Relation representing equality between two tagged coordinate domains. -/
def EqTagRel (h : Nat → Nat) (i j : Nat) : α :=
  BInter M
    (DerivedUProduct M (TagDomain M h i) (TagDomain M h j))
    M.interRel

 theorem mem_eqTagRel_on_assignment (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (ρ : Nat → α) (i j : Nat)
    (hType : h i = h j) :
    M.mem (UPair M (NormTag M h i (ρ i)) (NormTag M h j (ρ j)))
      (EqTagRel M h i j) ↔ ρ i = ρ j := by
  rw [EqTagRel, mem_bInter, mem_interRel_upair M hExt]
  have hProd : M.mem
      (UPair M (NormTag M h i (ρ i)) (NormTag M h j (ρ j)))
      (DerivedUProduct M (TagDomain M h i) (TagDomain M h j)) :=
    (mem_derivedUProduct M hExt _ _ _).mpr
      ⟨NormTag M h i (ρ i), NormTag M h j (ρ j),
        normTag_mem_domain M hExt h i (ρ i),
        normTag_mem_domain M hExt h j (ρ j), rfl⟩
  constructor
  · rintro ⟨-, hInter⟩
    by_cases hij : i = j
    · simpa [hij]
    · have hNorm := (intersects_tagVals_of_ne M hExt hij
        (IterSingleton M (h i) (ρ i))
        (IterSingleton M (h j) (ρ j))).mp hInter
      apply iterSingleton_injective M (h i)
      simpa [hType] using hNorm
  · intro hρ
    constructor
    · exact hProd
    · by_cases hij : i = j
      · subst j
        exact ⟨Marker M i,
          (mem_upair M _ _ _).mpr (Or.inl rfl),
          (mem_upair M _ _ _).mpr (Or.inl rfl)⟩
      · apply (intersects_tagVals_of_ne M hExt hij
          (IterSingleton M (h i) (ρ i))
          (IterSingleton M (h j) (ρ j))).mpr
        rw [hType, hρ]

/-! ## Decoding tagged values -/

/-- Relates a tag `d_i(z)` to the double singleton `{{z}}`. -/
def Decode (h : Nat → Nat) (i : Nat) : α :=
  BInter M
    (DerivedUProduct M
      (TagDomain M h i)
      (NormSet M (h i + 2)))
    M.interRel

theorem doubleNorm_one (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (a : α) :
    M.mem (IterSingleton M (h i + 2) a) (FregeOne M) := by
  have hs : h i + 2 = (h i + 1) + 1 := by rfl
  rw [hs]
  exact iterSingleton_succ_mem_fregeOne M hExt (h i + 1) a

 theorem normTag_ne_doubleNorm (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (a b : α) :
    NormTag M h i a ≠ IterSingleton M (h i + 2) b := by
  intro hEq
  have hTagTwo := tagVal_two M hExt i (IterSingleton M (h i) a)
  have hRightOne : M.mem (IterSingleton M (h i + 2) b) (FregeOne M) := by
    have hs : h i + 2 = (h i + 1) + 1 := by rfl
    rw [hs]
    exact iterSingleton_succ_mem_fregeOne M hExt (h i + 1) b
  change M.mem (NormTag M h i a) (FregeTwo M) at hTagTwo
  rw [hEq] at hTagTwo
  exact fregeOne_fregeTwo_disjoint M hExt hRightOne hTagTwo

 theorem mem_decode_left (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (a x : α) :
    M.mem (UPair M (NormTag M h i a) x) (Decode M h i) ↔
      x = IterSingleton M (h i + 2) a := by
  rw [Decode, mem_bInter, mem_derivedUProduct M hExt,
    mem_interRel_upair M hExt]
  constructor
  · rintro ⟨⟨p, q, hpD, hqN, hPair⟩, hInter⟩
    have hxN : M.mem x (NormSet M (h i + 2)) := by
      rcases (upair_eq_upair_iff M hExt
        (NormTag M h i a) x p q).mp hPair with hs | hs
      · simpa [hs.2] using hqN
      · have hTagN : M.mem (NormTag M h i a) (NormSet M (h i + 2)) := by
          simpa [hs.1] using hqN
        rcases (mem_normSet M hExt (h i + 2) _).mp hTagN with ⟨c, hc⟩
        have hTagOne : M.mem (NormTag M h i a) (FregeOne M) := by
          rw [hc]
          have hsuc : h i + 2 = (h i + 1) + 1 := by rfl
          rw [hsuc]
          exact iterSingleton_succ_mem_fregeOne M hExt (h i + 1) c
        exact False.elim (fregeOne_fregeTwo_disjoint M hExt hTagOne
          (tagVal_two M hExt i (IterSingleton M (h i) a)))
    rcases (mem_normSet M hExt (h i + 2) x).mp hxN with ⟨b, hxb⟩
    rw [hxb] at hInter
    rcases hInter with ⟨z, hzTag, hzDouble⟩
    have hsuc : h i + 2 = (h i + 1) + 1 := by rfl
    rw [hsuc, IterSingleton, M.mem_singleton] at hzDouble
    rw [NormTag, TagVal, mem_upair] at hzTag
    rcases hzTag with hzMarker | hzValue
    · have hMarkerEq : Marker M i = IterSingleton M (h i + 1) b :=
        hzMarker.symm.trans hzDouble
      apply False.elim
      apply marker_not_one M hExt i
      rw [hMarkerEq]
      exact iterSingleton_succ_mem_fregeOne M hExt (h i) b
    · have hValueEq :
          M.singleton (IterSingleton M (h i) a) =
            IterSingleton M (h i + 1) b := hzValue.symm.trans hzDouble
      rw [IterSingleton] at hValueEq
      have hNormEq : IterSingleton M (h i) a = IterSingleton M (h i) b :=
        singleton_injective_basic M hValueEq
      have hab : a = b := iterSingleton_injective M (h i) hNormEq
      rw [hxb, hab]
  · intro hxa
    subst x
    constructor
    · exact ⟨NormTag M h i a, IterSingleton M (h i + 2) a,
        normTag_mem_domain M hExt h i a,
        (mem_normSet M hExt (h i + 2) _).mpr ⟨a, rfl⟩,
        rfl⟩
    · rw [NormTag, TagVal]
      have hsuc : h i + 2 = (h i + 1) + 1 := by rfl
      rw [hsuc, IterSingleton]
      refine ⟨IterSingleton M (h i + 1) a, ?_, ?_⟩
      · rw [mem_upair]
        right
        rfl
      · exact (M.mem_singleton _ _).mpr rfl

theorem mem_decode (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (y : α) :
    M.mem y (Decode M h i) ↔
      ∃ a, y = UPair M (NormTag M h i a)
                         (IterSingleton M (h i + 2) a) := by
  constructor
  · intro hy
    have hProd := (mem_bInter M
      (DerivedUProduct M (TagDomain M h i) (NormSet M (h i + 2)))
      M.interRel y).mp (by simpa [Decode] using hy) |>.1
    rcases (mem_derivedUProduct M hExt _ _ y).mp hProd with
      ⟨p, q, hp, hq, hyPair⟩
    rcases (mem_tagDomain M hExt h i p).mp hp with ⟨a, hpa⟩
    rw [hpa] at hyPair
    have hDecodeQuery :
        M.mem (UPair M (NormTag M h i a) q) (Decode M h i) := by
      rw [← hyPair]
      exact hy
    have hqEq := (mem_decode_left M hExt h i a q).mp hDecodeQuery
    exact ⟨a, by rw [hyPair, hqEq]⟩
  · rintro ⟨a, rfl⟩
    exact (mem_decode_left M hExt h i a _).mpr rfl

/-! ## Transport of an unordered relation into two tagged coordinate sorts -/

/-- Transport a relation on normalized values to tagged coordinates `i,j`. -/
def TagTransport (h : Nat → Nat) (i j : Nat) (R : α) : α :=
  BInter M
    (M.ucomp
      (M.ucomp (Decode M h i) (ULiftIter M 2 R))
      (Decode M h j))
    (DerivedUProduct M (TagDomain M h i) (TagDomain M h j))

 theorem mem_tagTransport (hExt : NonemptyExtensional M)
    (h : Nat → Nat) {i j : Nat} (hij : i ≠ j)
    (R : α) (a b : α) :
    M.mem (UPair M (NormTag M h i a) (NormTag M h j b))
      (TagTransport M h i j R) ↔
    M.mem (UPair M (IterSingleton M (h i) a)
                   (IterSingleton M (h j) b)) R := by
  rw [TagTransport, mem_bInter]
  have hProd : M.mem
      (UPair M (NormTag M h i a) (NormTag M h j b))
      (DerivedUProduct M (TagDomain M h i) (TagDomain M h j)) :=
    (mem_derivedUProduct M hExt _ _ _).mpr
      ⟨NormTag M h i a, NormTag M h j b,
        normTag_mem_domain M hExt h i a,
        normTag_mem_domain M hExt h j b, rfl⟩
  constructor
  · rintro ⟨hComp, -⟩
    rcases (mem_ucomp_canonical M hExt
        (M.ucomp (Decode M h i) (ULiftIter M 2 R))
        (Decode M h j)
        (UPair M (NormTag M h i a) (NormTag M h j b))).mp hComp with
      ⟨u, v, w, hOut, hInner, hDecJ⟩

    rcases (mem_decode M hExt h j (UPair M v w)).mp hDecJ with
      ⟨c, hDecEq⟩
    have hDecEnds := (upair_eq_upair_iff M hExt
      v w (NormTag M h j c) (IterSingleton M (h j + 2) c)).mp hDecEq

    have hOutEnds := (upair_eq_upair_iff M hExt
      (NormTag M h i a) (NormTag M h j b) u w).mp hOut

    have hwTwo : M.mem w (FregeTwo M) := by
      rcases hOutEnds with hs | hs
      · rw [← hs.2]
        exact tagVal_two M hExt j (IterSingleton M (h j) b)
      · rw [← hs.1]
        exact tagVal_two M hExt i (IterSingleton M (h i) a)

    have hvc_wc :
        v = IterSingleton M (h j + 2) c ∧ w = NormTag M h j c := by
      rcases hDecEnds with hs | hs
      · have hwOne : M.mem w (FregeOne M) := by
          rw [hs.2]
          exact doubleNorm_one M hExt h j c
        exact False.elim
          (fregeOne_fregeTwo_disjoint M hExt hwOne hwTwo)
      · exact ⟨hs.1, hs.2⟩

    have hu : u = NormTag M h i a := by
      rcases hOutEnds with hs | hs
      · exact hs.1.symm
      · have hBad : NormTag M h i a = NormTag M h j c :=
          hs.1.trans hvc_wc.2
        exact False.elim (hij ((normTag_eq_iff M hExt h i j a c).mp hBad |>.1))

    have hbc : b = c := by
      rcases hOutEnds with hs | hs
      · have hEq : NormTag M h j b = NormTag M h j c :=
          hs.2.trans hvc_wc.2
        exact (normTag_eq_iff M hExt h j j b c).mp hEq |>.2
      · have hBad : NormTag M h i a = NormTag M h j c :=
          hs.1.trans hvc_wc.2
        exact False.elim (hij ((normTag_eq_iff M hExt h i j a c).mp hBad |>.1))

    have hw : w = NormTag M h j b := by
      rw [hvc_wc.2, ← hbc]
    have hv : v = IterSingleton M (h j + 2) b := by
      rw [hvc_wc.1, ← hbc]
    rw [hu, hv] at hInner

    rcases (mem_ucomp_canonical M hExt
        (Decode M h i) (ULiftIter M 2 R)
        (UPair M (NormTag M h i a) (IterSingleton M (h j + 2) b))).mp hInner with
      ⟨p, q, r, hOut2, hDecI, hLift⟩

    rcases (mem_decode M hExt h i (UPair M p q)).mp hDecI with
      ⟨d, hDecIEq⟩
    have hDecIEnds := (upair_eq_upair_iff M hExt
      p q (NormTag M h i d) (IterSingleton M (h i + 2) d)).mp hDecIEq

    rcases (mem_uLiftIter_succ M hExt 1 R (UPair M q r)).mp hLift with
      ⟨x, z, hxzR, hLiftEq⟩
    have hLiftEndsOne :
        M.mem q (FregeOne M) ∧ M.mem r (FregeOne M) := by
      have hEq := (upair_eq_upair_iff M hExt q r
        (IterSingleton M 2 x) (IterSingleton M 2 z)).mp hLiftEq
      rcases hEq with hs | hs
      · constructor
        · rw [hs.1]
          exact iterSingleton_succ_mem_fregeOne M hExt 1 x
        · rw [hs.2]
          exact iterSingleton_succ_mem_fregeOne M hExt 1 z
      · constructor
        · rw [hs.1]
          exact iterSingleton_succ_mem_fregeOne M hExt 1 z
        · rw [hs.2]
          exact iterSingleton_succ_mem_fregeOne M hExt 1 x

    have hOut2Ends := (upair_eq_upair_iff M hExt
      (NormTag M h i a) (IterSingleton M (h j + 2) b) p r).mp hOut2

    have hp : p = NormTag M h i a := by
      rcases hOut2Ends with hs | hs
      · exact hs.1.symm
      · have hrTwo : M.mem r (FregeTwo M) := by
          rw [← hs.1]
          exact tagVal_two M hExt i (IterSingleton M (h i) a)
        exact False.elim
          (fregeOne_fregeTwo_disjoint M hExt hLiftEndsOne.2 hrTwo)

    have hr : r = IterSingleton M (h j + 2) b := by
      rcases hOut2Ends with hs | hs
      · exact hs.2.symm
      · have hrTwo : M.mem r (FregeTwo M) := by
          rw [← hs.1]
          exact tagVal_two M hExt i (IterSingleton M (h i) a)
        exact False.elim
          (fregeOne_fregeTwo_disjoint M hExt hLiftEndsOne.2 hrTwo)

    rw [hp] at hDecI
    have hq : q = IterSingleton M (h i + 2) a :=
      (mem_decode_left M hExt h i a q).mp hDecI
    rw [hq, hr] at hLift
    exact (mem_uLiftIter_upair M hExt 2 R
      (IterSingleton M (h i) a) (IterSingleton M (h j) b)).mp
      (by simpa [IterSingleton] using hLift)

  · intro hR
    constructor
    · apply (mem_ucomp_canonical M hExt
        (M.ucomp (Decode M h i) (ULiftIter M 2 R))
        (Decode M h j) _).mpr
      refine ⟨NormTag M h i a, IterSingleton M (h j + 2) b,
        NormTag M h j b, rfl, ?_, ?_⟩
      · apply (mem_ucomp_canonical M hExt
          (Decode M h i) (ULiftIter M 2 R) _).mpr
        refine ⟨NormTag M h i a, IterSingleton M (h i + 2) a,
          IterSingleton M (h j + 2) b, rfl, ?_, ?_⟩
        · exact (mem_decode_left M hExt h i a _).mpr rfl
        · have hLift := (mem_uLiftIter_upair M hExt 2 R
            (IterSingleton M (h i) a) (IterSingleton M (h j) b)).mpr hR
          simpa [IterSingleton] using hLift
      · have hDec := (mem_decode_left M hExt h j b
          (IterSingleton M (h j + 2) b)).mpr rfl
        rw [upair_comm M hExt]
        exact hDec
    · exact hProd

end DirectTags
