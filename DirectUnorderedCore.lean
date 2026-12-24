import FiveAxiomDirectBasisNE

/-!
# Direct unordered calculus for stratified comprehension

This file deliberately avoids the Kuratowski ordered-pair machinery of the
later part of `FiveAxiomBasis.lean`.  It builds the pieces needed for a direct
Hailperin-style compiler from the native unordered operations.

The only imported mathematical assumptions are those packaged in
`FiveAxiomBasis.Basis`, together with extensionality restricted to nonempty
objects when canonical equality of unordered pairs is needed.
-/

universe u

namespace DirectUnorderedCore

open FiveAxiomBasis

variable {α : Type u} (M : Basis α)

/-! ## Finite singleton iteration -/

def IterSingleton : Nat → α → α
  | 0, a => a
  | n + 1, a => M.singleton (IterSingleton n a)

@[simp] theorem iterSingleton_zero (a : α) :
    IterSingleton M 0 a = a := rfl

@[simp] theorem iterSingleton_succ (n : Nat) (a : α) :
    IterSingleton M (n + 1) a = M.singleton (IterSingleton M n a) := rfl

@[simp] theorem iterSingleton_singleton (n : Nat) (a : α) :
    IterSingleton M n (M.singleton a) =
      M.singleton (IterSingleton M n a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [iterSingleton_succ, ih, iterSingleton_succ]

 theorem iterSingleton_injective (n : Nat) {a b : α}
    (h : IterSingleton M n a = IterSingleton M n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih =>
      exact ih (singleton_injective_basic M h)

theorem iterSingleton_succ_mem_fregeOne (hExt : NonemptyExtensional M)
    (n : Nat) (a : α) :
    M.mem (IterSingleton M (n + 1) a) (FregeOne M) := by
  rw [IterSingleton]
  exact (mem_fregeOne M hExt _).mpr ⟨IterSingleton M n a, rfl⟩

/-! The object containing exactly the `n`-fold singletons of members of `A`. -/

def SingletonIterSet : Nat → α → α
  | 0, A => A
  | n + 1, A =>
      SingletonPower M (FregeOne M) (SingletonIterSet n A)

@[simp] theorem mem_singletonIterSet (hExt : NonemptyExtensional M)
    (n : Nat) (A y : α) :
    M.mem y (SingletonIterSet M n A) ↔
      ∃ a, M.mem a A ∧ y = IterSingleton M n a := by
  induction n generalizing y with
  | zero =>
      constructor
      · intro hy
        exact ⟨y, hy, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ha
  | succ n ih =>
      rw [SingletonIterSet,
        mem_singletonPower M (fregeOne_spec M hExt)]
      constructor
      · rintro ⟨z, hz, hy⟩
        rcases (ih z).mp hz with ⟨a, ha, hza⟩
        refine ⟨a, ha, ?_⟩
        rw [hy, hza]
        rfl
      · rintro ⟨a, ha, hy⟩
        refine ⟨IterSingleton M n a, (ih _).mpr ⟨a, ha, rfl⟩, ?_⟩
        simpa [IterSingleton] using hy

/-! Repeated set union, used at the final type-lowering stage. -/

def SUnionIter : Nat → α → α
  | 0, A => A
  | n + 1, A => SUnionIter n (M.sUnion A)

@[simp] theorem sUnionIter_zero (A : α) : SUnionIter M 0 A = A := rfl

@[simp] theorem sUnionIter_succ (n : Nat) (A : α) :
    SUnionIter M (n + 1) A = SUnionIter M n (M.sUnion A) := rfl

/-! One-step lowering of a set of singleton images. -/

theorem mem_sUnion_of_singleton_image_spec
    (A : α) (P : α → Prop)
    (hA : ∀ y, M.mem y A ↔ ∃ a, P a ∧ y = M.singleton a)
    (y : α) :
    M.mem y (M.sUnion A) ↔ P y := by
  rw [M.mem_sUnion]
  constructor
  · rintro ⟨k, hk, hyk⟩
    rcases (hA k).mp hk with ⟨a, ha, hka⟩
    rw [hka, M.mem_singleton] at hyk
    simpa [hyk] using ha
  · intro hy
    exact ⟨M.singleton y, (hA _).mpr ⟨y, hy, rfl⟩,
      (M.mem_singleton y y).mpr rfl⟩

/-! If `A` consists exactly of `n`-fold singletons satisfying `P`, repeated
union lowers them back to the underlying objects. -/

theorem mem_sUnionIter_of_iterSingleton_spec
    (n : Nat) (A : α) (P : α → Prop)
    (hA : ∀ y, M.mem y A ↔ ∃ a, P a ∧ y = IterSingleton M n a)
    (y : α) :
    M.mem y (SUnionIter M n A) ↔ P y := by
  induction n generalizing A y with
  | zero =>
      rw [sUnionIter_zero]
      constructor
      · intro hy
        rcases (hA y).mp hy with ⟨a, ha, hya⟩
        simpa [IterSingleton] using hya ▸ ha
      · intro hy
        exact (hA y).mpr ⟨y, hy, rfl⟩
  | succ n ih =>
      rw [sUnionIter_succ]
      have hUnion : ∀ z, M.mem z (M.sUnion A) ↔
          ∃ a, P a ∧ z = IterSingleton M n a := by
        intro z
        rw [M.mem_sUnion]
        constructor
        · rintro ⟨k, hk, hzk⟩
          rcases (hA k).mp hk with ⟨a, ha, hka⟩
          rw [hka, IterSingleton, M.mem_singleton] at hzk
          exact ⟨a, ha, hzk⟩
        · rintro ⟨a, ha, hza⟩
          refine ⟨IterSingleton M (n + 1) a,
            (hA _).mpr ⟨a, ha, rfl⟩, ?_⟩
          rw [IterSingleton, M.mem_singleton]
          exact hza
      exact ih (M.sUnion A) hUnion y

/-! ## Exact doubletons and the one/two sort separation -/

theorem mem_fregeTwo_upair_iff (hExt : NonemptyExtensional M) (a b : α) :
    M.mem (UPair M a b) (FregeTwo M) ↔ a ≠ b := by
  rw [mem_fregeTwo M hExt]
  constructor
  · rintro ⟨-, hNotSingleton⟩ hab
    apply hNotSingleton
    refine ⟨b, ?_⟩
    rw [hab]
    exact (singleton_eq_upair_self M hExt b).symm
  · intro hab
    constructor
    · exact (mem_allUPairs M (UPair M a b)).mpr
        ⟨a, b, pair_upair M a b⟩
    · rintro ⟨c, hc⟩
      have hEnds := (upair_eq_singleton_iff M hExt a b c).mp hc
      exact hab (hEnds.1.trans hEnds.2.symm)

 theorem fregeOne_fregeTwo_disjoint (hExt : NonemptyExtensional M) {x : α}
    (hOne : M.mem x (FregeOne M)) (hTwo : M.mem x (FregeTwo M)) : False := by
  rcases (mem_fregeOne M hExt x).mp hOne with ⟨a, hxa⟩
  have hNot := (mem_fregeTwo M hExt x).mp hTwo |>.2
  exact hNot ⟨a, hxa⟩

theorem ne_of_fregeTwo_fregeOne (hExt : NonemptyExtensional M)
    {x y : α} (hx : M.mem x (FregeTwo M)) (hy : M.mem y (FregeOne M)) :
    x ≠ y := by
  intro hxy
  rw [hxy] at hx
  exact fregeOne_fregeTwo_disjoint M hExt hy hx

 theorem exactDoubleton_eq_upair_of_two_members
    (hExt : NonemptyExtensional M) {q a b : α}
    (hqTwo : M.mem q (FregeTwo M))
    (ha : M.mem a q) (hb : M.mem b q) (hab : a ≠ b) :
    q = UPair M a b := by
  have hqPair : M.mem q (AllUPairs M) :=
    (mem_fregeTwo M hExt q).mp hqTwo |>.1
  rcases (mem_allUPairs M q).mp hqPair with ⟨p, r, hpr⟩
  have hq : q = UPair M p r := eq_upair_of_pair M hExt hpr
  have ha' : a = p ∨ a = r := by
    rw [hq, mem_upair] at ha
    exact ha
  have hb' : b = p ∨ b = r := by
    rw [hq, mem_upair] at hb
    exact hb
  rcases ha' with hap | har <;> rcases hb' with hbp | hbr
  · exact False.elim (hab (hap.trans hbp.symm))
  · rw [hq, hap, hbr]
  · rw [hq, har, hbp]
    exact upair_comm M hExt p r
  · exact False.elim (hab (har.trans hbr.symm))

/-! ## Native unordered singleton lifting -/

/-- Incidence edges from singleton objects to exact-doubleton members of `Q`. -/
def UIncidence (Q : α) : α :=
  BInter M
    (MembershipStar M)
    (DerivedUProduct M (FregeOne M) (BInter M Q (FregeTwo M)))

@[simp] theorem mem_uIncidence (hExt : NonemptyExtensional M) (Q y : α) :
    M.mem y (UIncidence M Q) ↔
      ∃ a q,
        M.mem q Q ∧ M.mem q (FregeTwo M) ∧ M.mem a q ∧
        y = UPair M (M.singleton a) q := by
  rw [UIncidence, mem_bInter,
    mem_membershipStar M hExt,
    mem_derivedUProduct M hExt]
  constructor
  · rintro ⟨⟨a, x, hax, hy⟩, s, q, hsOne, hqParts, hy'⟩
    have hEq : UPair M (M.singleton a) x = UPair M s q := hy.symm.trans hy'
    rcases (upair_eq_upair_iff M hExt _ _ _ _).mp hEq with h | h
    · have hqQ : M.mem q Q :=
        (mem_bInter M Q (FregeTwo M) q).mp hqParts |>.1
      have hqTwo : M.mem q (FregeTwo M) :=
        (mem_bInter M Q (FregeTwo M) q).mp hqParts |>.2
      refine ⟨a, q, hqQ, hqTwo, ?_, ?_⟩
      · simpa [h.2] using hax
      · rw [hy, h.2]
    · have hsaOne : M.mem (M.singleton a) (FregeOne M) :=
        (mem_fregeOne M hExt (M.singleton a)).mpr ⟨a, rfl⟩
      have hqTwo : M.mem q (FregeTwo M) :=
        (mem_bInter M Q (FregeTwo M) q).mp hqParts |>.2
      have hsaTwo : M.mem (M.singleton a) (FregeTwo M) := by
        rw [h.1]
        exact hqTwo
      exact False.elim (fregeOne_fregeTwo_disjoint M hExt hsaOne hsaTwo)
  · rintro ⟨a, q, hqQ, hqTwo, haq, hy⟩
    constructor
    · exact ⟨a, q, haq, hy⟩
    · exact ⟨M.singleton a, q,
        (mem_fregeOne M hExt (M.singleton a)).mpr ⟨a, rfl⟩,
        (mem_bInter M Q (FregeTwo M) q).mpr ⟨hqQ, hqTwo⟩,
        hy⟩

/-- Raise both endpoints of every unordered edge by one singleton. -/
def ULift (Q : α) : α :=
  BUnion M
    (SingletonPower M (FregeOne M) (BInter M Q (FregeOne M)))
    (BInter M
      (BInter M
        (M.ucomp (UIncidence M Q) (UIncidence M Q))
        (DerivedUProduct M (FregeOne M) (FregeOne M)))
      (FregeTwo M))

@[simp] theorem mem_uLift (hExt : NonemptyExtensional M) (Q y : α) :
    M.mem y (ULift M Q) ↔
      ∃ a b,
        M.mem (UPair M a b) Q ∧
        y = UPair M (M.singleton a) (M.singleton b) := by
  rw [ULift, mem_bUnion]
  constructor
  · intro hy
    rcases hy with hSingle | hDouble
    · rcases (mem_singletonPower M (fregeOne_spec M hExt)
          (BInter M Q (FregeOne M)) y).mp hSingle with
        ⟨q, hqParts, hyq⟩
      rcases (mem_bInter M Q (FregeOne M) q).mp hqParts with ⟨hqQ, hqOne⟩
      rcases (mem_fregeOne M hExt q).mp hqOne with ⟨a, hqa⟩
      refine ⟨a, a, ?_, ?_⟩
      · rw [← singleton_eq_upair_self M hExt a]
        simpa [hqa] using hqQ
      · rw [hyq, hqa]
        exact singleton_eq_upair_self M hExt (M.singleton a)
    · rcases (mem_bInter M
          (BInter M
            (M.ucomp (UIncidence M Q) (UIncidence M Q))
            (DerivedUProduct M (FregeOne M) (FregeOne M)))
          (FregeTwo M) y).mp hDouble with
        ⟨hCore, hyTwo⟩
      rcases (mem_bInter M
          (M.ucomp (UIncidence M Q) (UIncidence M Q))
          (DerivedUProduct M (FregeOne M) (FregeOne M)) y).mp hCore with
        ⟨hyComp, hyOneProd⟩
      rcases (mem_ucomp_canonical M hExt
          (UIncidence M Q) (UIncidence M Q) y).mp hyComp with
        ⟨u, v, w, hyuw, huv, hvw⟩
      rcases (mem_derivedUProduct M hExt
          (FregeOne M) (FregeOne M) y).mp hyOneProd with
        ⟨s, t, hsOne, htOne, hyst⟩
      have huOne : M.mem u (FregeOne M) := by
        rcases (upair_eq_upair_iff M hExt u w s t).mp (hyuw.symm.trans hyst) with h | h
        · simpa [h.1] using hsOne
        · simpa [h.1] using htOne
      have hwOne : M.mem w (FregeOne M) := by
        rcases (upair_eq_upair_iff M hExt u w s t).mp (hyuw.symm.trans hyst) with h | h
        · simpa [h.2] using htOne
        · simpa [h.2] using hsOne
      rcases (mem_uIncidence M hExt Q (UPair M u v)).mp huv with
        ⟨a, q1, hq1Q, hq1Two, haq1, huvEq⟩
      rcases (mem_uIncidence M hExt Q (UPair M v w)).mp hvw with
        ⟨b, q2, hq2Q, hq2Two, hbq2, hvwEq⟩
      have huvEnds :=
        (upair_eq_upair_iff M hExt u v (M.singleton a) q1).mp huvEq
      have hu : u = M.singleton a := by
        rcases huvEnds with h | h
        · exact h.1
        · exact False.elim
            (fregeOne_fregeTwo_disjoint M hExt huOne (by simpa [h.1] using hq1Two))
      have hvq1 : v = q1 := by
        rcases huvEnds with h | h
        · exact h.2
        · exact False.elim
            (fregeOne_fregeTwo_disjoint M hExt huOne (by simpa [h.1] using hq1Two))
      have hvwEnds :=
        (upair_eq_upair_iff M hExt v w (M.singleton b) q2).mp hvwEq
      have hw : w = M.singleton b := by
        rcases hvwEnds with h | h
        · have hwTwo : M.mem w (FregeTwo M) := by simpa [h.2] using hq2Two
          exact False.elim (fregeOne_fregeTwo_disjoint M hExt hwOne hwTwo)
        · exact h.2
      have hvq2 : v = q2 := by
        rcases hvwEnds with h | h
        · have hwTwo : M.mem w (FregeTwo M) := by simpa [h.2] using hq2Two
          exact False.elim (fregeOne_fregeTwo_disjoint M hExt hwOne hwTwo)
        · exact h.1
      have hq : q1 = q2 := hvq1.symm.trans hvq2
      have hab : a ≠ b := by
        intro hab
        have huw : u = w := by rw [hu, hw, hab]
        have hySingleton : y = M.singleton u := by
          rw [hyuw, huw]
          exact (singleton_eq_upair_self M hExt w).symm
        have hNot := (mem_fregeTwo M hExt y).mp hyTwo |>.2
        exact hNot ⟨u, hySingleton⟩
      have hq1Eq : q1 = UPair M a b :=
        exactDoubleton_eq_upair_of_two_members M hExt hq1Two haq1
          (by simpa [← hq] using hbq2) hab
      refine ⟨a, b, ?_, ?_⟩
      · rw [← hq1Eq]
        exact hq1Q
      · rw [hyuw, hu, hw]
  · rintro ⟨a, b, habQ, hy⟩
    by_cases hab : a = b
    · subst b
      left
      apply (mem_singletonPower M (fregeOne_spec M hExt)
        (BInter M Q (FregeOne M)) y).mpr
      refine ⟨UPair M a a, ?_, ?_⟩
      · apply (mem_bInter M Q (FregeOne M) (UPair M a a)).mpr
        constructor
        · exact habQ
        · rw [← singleton_eq_upair_self M hExt a]
          exact (mem_fregeOne M hExt (M.singleton a)).mpr ⟨a, rfl⟩
      · rw [hy]
        rw [← singleton_eq_upair_self M hExt a]
        exact (singleton_eq_upair_self M hExt (M.singleton a)).symm
    · right
      apply (mem_bInter M
        (BInter M
          (M.ucomp (UIncidence M Q) (UIncidence M Q))
          (DerivedUProduct M (FregeOne M) (FregeOne M)))
        (FregeTwo M) y).mpr
      constructor
      · apply (mem_bInter M
          (M.ucomp (UIncidence M Q) (UIncidence M Q))
          (DerivedUProduct M (FregeOne M) (FregeOne M)) y).mpr
        constructor
        · apply (mem_ucomp_canonical M hExt
            (UIncidence M Q) (UIncidence M Q) y).mpr
          refine ⟨M.singleton a, UPair M a b, M.singleton b, hy, ?_, ?_⟩
          · apply (mem_uIncidence M hExt Q _).mpr
            exact ⟨a, UPair M a b, habQ,
              (mem_fregeTwo_upair_iff M hExt a b).mpr hab,
              (mem_upair M a b a).mpr (Or.inl rfl), rfl⟩
          · apply (mem_uIncidence M hExt Q _).mpr
            refine ⟨b, UPair M a b, habQ,
              (mem_fregeTwo_upair_iff M hExt a b).mpr hab,
              (mem_upair M a b b).mpr (Or.inr rfl), ?_⟩
            exact upair_comm M hExt (UPair M a b) (M.singleton b)
        · exact (mem_derivedUProduct M hExt
            (FregeOne M) (FregeOne M) y).mpr
            ⟨M.singleton a, M.singleton b,
              (mem_fregeOne M hExt (M.singleton a)).mpr ⟨a, rfl⟩,
              (mem_fregeOne M hExt (M.singleton b)).mpr ⟨b, rfl⟩,
              hy⟩
      · rw [hy]
        exact (mem_fregeTwo_upair_iff M hExt
          (M.singleton a) (M.singleton b)).mpr
          (fun hs => hab (singleton_injective_basic M hs))

/-- Iterate the native unordered singleton lift. -/
def ULiftIter : Nat → α → α
  | 0, Q => Q
  | n + 1, Q => ULift M (ULiftIter n Q)

theorem mem_uLiftIter_succ (hExt : NonemptyExtensional M)
    (n : Nat) (Q y : α) :
    M.mem y (ULiftIter M (n + 1) Q) ↔
      ∃ a b,
        M.mem (UPair M a b) Q ∧
        y = UPair M (IterSingleton M (n + 1) a)
                    (IterSingleton M (n + 1) b) := by
  induction n generalizing y with
  | zero =>
      rw [ULiftIter, mem_uLift M hExt]
      constructor
      · rintro ⟨a, b, hab, hy⟩
        exact ⟨a, b, hab, by simpa [IterSingleton] using hy⟩
      · rintro ⟨a, b, hab, hy⟩
        exact ⟨a, b, hab, by simpa [IterSingleton] using hy⟩
  | succ n ih =>
      rw [ULiftIter, mem_uLift M hExt]
      constructor
      · rintro ⟨u, v, huv, hy⟩
        rcases (ih (UPair M u v)).mp huv with ⟨a, b, hab, huvEq⟩
        have hEnds := (upair_eq_upair_iff M hExt u v
          (IterSingleton M (n + 1) a)
          (IterSingleton M (n + 1) b)).mp huvEq
        rcases hEnds with h | h
        · refine ⟨a, b, hab, ?_⟩
          rw [hy, h.1, h.2]
          rfl
        · refine ⟨a, b, hab, ?_⟩
          rw [hy, h.1, h.2]
          rw [upair_comm M hExt]
          rfl
      · rintro ⟨a, b, hab, hy⟩
        refine ⟨IterSingleton M (n + 1) a,
          IterSingleton M (n + 1) b, ?_, ?_⟩
        · exact (ih _).mpr ⟨a, b, hab, rfl⟩
        · simpa [IterSingleton] using hy

/-! A canonical-query version of iterated lifting.  This is the form used by
all later constructions and avoids making any claim about non-pair elements
of a relation. -/

theorem mem_uLiftIter_upair (hExt : NonemptyExtensional M)
    (n : Nat) (Q a b : α) :
    M.mem (UPair M (IterSingleton M n a) (IterSingleton M n b))
        (ULiftIter M n Q) ↔
      M.mem (UPair M a b) Q := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [ULiftIter, mem_uLift M hExt]
      constructor
      · rintro ⟨u, v, huv, hout⟩
        have hout' :
            UPair M (M.singleton (IterSingleton M n a))
              (M.singleton (IterSingleton M n b)) =
            UPair M (M.singleton u) (M.singleton v) := by
          simpa [IterSingleton] using hout
        have hEnds := (upair_eq_upair_iff M hExt
          (M.singleton (IterSingleton M n a))
          (M.singleton (IterSingleton M n b))
          (M.singleton u) (M.singleton v)).mp hout' 
        rcases hEnds with h | h
        · have hua : u = IterSingleton M n a :=
            singleton_injective_basic M h.1.symm
          have hvb : v = IterSingleton M n b :=
            singleton_injective_basic M h.2.symm
          rw [hua, hvb] at huv
          exact ih.mp huv
        · have hub : u = IterSingleton M n b :=
            singleton_injective_basic M h.2.symm
          have hva : v = IterSingleton M n a :=
            singleton_injective_basic M h.1.symm
          rw [hub, hva] at huv
          have hswap :
              UPair M (IterSingleton M n b) (IterSingleton M n a) =
                UPair M (IterSingleton M n a) (IterSingleton M n b) :=
            upair_comm M hExt _ _
          rw [hswap] at huv
          exact ih.mp huv
      · intro hab
        refine ⟨IterSingleton M n a, IterSingleton M n b, ih.mpr hab, rfl⟩

/-! ## Direct membership coding -/

theorem mem_membershipStar_upair (hExt : NonemptyExtensional M) (a b : α) :
    M.mem (UPair M (M.singleton a) b) (MembershipStar M) ↔ M.mem a b := by
  rw [mem_membershipStar M hExt]
  constructor
  · rintro ⟨c, x, hcx, hEq⟩
    rcases (upair_eq_upair_iff M hExt
      (M.singleton a) b (M.singleton c) x).mp hEq with h | h
    · have hac : a = c := singleton_injective_basic M h.1
      simpa [hac, h.2] using hcx
    · have hxa : x = M.singleton a := h.1.symm
      have hbsc : b = M.singleton c := h.2
      rw [hxa, M.mem_singleton] at hcx
      have hca : c = a := hcx
      rw [hbsc, hca, M.mem_singleton]
  · intro hab
    exact ⟨a, b, hab, rfl⟩

/-! The raw membership relation, lifted to arbitrary finite singleton height. -/

theorem mem_raisedMembership_upair (hExt : NonemptyExtensional M)
    (k : Nat) (a b : α) :
    M.mem
      (UPair M (IterSingleton M (k + 1) a) (IterSingleton M k b))
      (ULiftIter M k (MembershipStar M)) ↔
      M.mem a b := by
  have hLift := mem_uLiftIter_upair M hExt k (MembershipStar M)
      (M.singleton a) b
  simpa [IterSingleton, iterSingleton_singleton M k a] using
    (hLift.trans (mem_membershipStar_upair M hExt a b))

end DirectUnorderedCore
