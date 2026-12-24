import DirectTuples

/-!
# Direct syntax compiler for stratified formulas

The compiler in this file uses only the native unordered machinery developed
in `DirectUnorderedCore`, `DirectTags`, and `DirectTuples`.
-/

universe u

namespace DirectCompiler

open FiveAxiomBasis
open DirectUnorderedCore
open DirectTags
open DirectTuples

variable {α : Type u} (M : Basis α)

/-! ## Syntax, semantics, and reverse-height stratification -/

inductive Formula where
  | eq   : Nat → Nat → Formula
  | mem  : Nat → Nat → Formula
  | neg  : Formula → Formula
  | conj : Formula → Formula → Formula
  | ex   : Nat → Formula → Formula
  deriving Repr

/-- Functional update of an assignment. -/
def Update (ρ : Nat → α) (i : Nat) (a : α) : Nat → α :=
  fun j => if j = i then a else ρ j

@[simp] theorem update_same (ρ : Nat → α) (i : Nat) (a : α) :
    Update ρ i a i = a := by simp [Update]

 theorem update_ne (ρ : Nat → α) {i j : Nat} (a : α) (hji : j ≠ i) :
    Update ρ i a j = ρ j := by simp [Update, hji]

/-- Ordinary semantics in the membership structure carried by `M`. -/
def Eval : Formula → (Nat → α) → Prop
  | .eq i j, ρ => ρ i = ρ j
  | .mem i j, ρ => M.mem (ρ i) (ρ j)
  | .neg φ, ρ => ¬ Eval φ ρ
  | .conj φ ψ, ρ => Eval φ ρ ∧ Eval ψ ρ
  | .ex i φ, ρ => ∃ a, Eval φ (Update ρ i a)

/-- Every variable index used by the formula is below `n`. -/
def VarsLt (n : Nat) : Formula → Prop
  | .eq i j => i < n ∧ j < n
  | .mem i j => i < n ∧ j < n
  | .neg φ => VarsLt n φ
  | .conj φ ψ => VarsLt n φ ∧ VarsLt n ψ
  | .ex i φ => i < n ∧ VarsLt n φ

/-- Reverse-height form of a stratification.  Equality preserves height;
    membership lowers it by exactly one: `h(source)=h(target)+1`.
    This is equivalent, on every finite formula, to the usual forward type
    assignment after subtracting all types from a sufficiently large bound. -/
def Stratified (h : Nat → Nat) : Formula → Prop
  | .eq i j => h i = h j
  | .mem i j => h i = h j + 1
  | .neg φ => Stratified h φ
  | .conj φ ψ => Stratified h φ ∧ Stratified h ψ
  | .ex _ φ => Stratified h φ

 theorem eval_congr_of_varsLt (φ : Formula) (n : Nat)
    (ρ σ : Nat → α) (hVars : VarsLt n φ)
    (hEq : ∀ i, i < n → ρ i = σ i) :
    Eval M φ ρ ↔ Eval M φ σ := by
  induction φ generalizing ρ σ with
  | eq i j =>
      simp [VarsLt] at hVars
      simp [Eval, hEq i hVars.1, hEq j hVars.2]
  | mem i j =>
      simp [VarsLt] at hVars
      simp [Eval, hEq i hVars.1, hEq j hVars.2]
  | neg φ ih =>
      simp [VarsLt] at hVars
      exact not_congr (ih ρ σ hVars hEq)
  | conj φ ψ ihφ ihψ =>
      rcases hVars with ⟨hvφ, hvψ⟩
      exact and_congr (ihφ ρ σ hvφ hEq) (ihψ ρ σ hvψ hEq)
  | ex i φ ih =>
      rcases hVars with ⟨hi, hvφ⟩
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨a, (ih (Update ρ i a) (Update σ i a) hvφ ?_).mp ha⟩
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [Update]
        · simp [Update, hji, hEq j hj]
      · rintro ⟨a, ha⟩
        refine ⟨a, (ih (Update ρ i a) (Update σ i a) hvφ ?_).mpr ha⟩
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [Update]
        · simp [Update, hji, hEq j hj]

/-! ## Tagged atomic relations -/

/-- Native tagged representation of a membership atom between coordinates. -/
def MemTagRel (h : Nat → Nat) (i j : Nat) : α :=
  TagTransport M h i j (ULiftIter M (h j) (MembershipStar M))

 theorem height_mem_indices_ne (h : Nat → Nat) {i j : Nat}
    (hType : h i = h j + 1) : i ≠ j := by
  intro hij
  subst j
  have hlt : h i < h i + 1 := Nat.lt_succ_self (h i)
  exact (Nat.ne_of_lt hlt) hType

 theorem mem_memTagRel_on_assignment (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (ρ : Nat → α) (i j : Nat)
    (hType : h i = h j + 1) :
    M.mem (UPair M (NormTag M h i (ρ i)) (NormTag M h j (ρ j)))
      (MemTagRel M h i j) ↔ M.mem (ρ i) (ρ j) := by
  rw [MemTagRel, mem_tagTransport M hExt h (height_mem_indices_ne h hType)]
  have hRaised := mem_raisedMembership_upair M hExt (h j) (ρ i) (ρ j)
  simpa [hType] using hRaised

/-! ## Atomic assignment sets via a singleton loop -/

/-- All unordered pairs of assignment tuples of the fixed arity. -/
def TuplePairs (h : Nat → Nat) (k : Nat) : α :=
  DerivedUProduct M (TupleSpaceAux M h k) (TupleSpaceAux M h k)

/-- Singleton loops at tuples satisfying the binary relation `R` between
    coordinates `i,j`. -/
def AtomLoops (h : Nat → Nat) (k i j : Nat) (R : α) : α :=
  BInter M
    (M.ucomp
      (M.ucomp
        (ProjAux M h k i)
        (ULiftIter M (k + 1) R))
      (ProjAux M h k j))
    (FregeOne M)

/-- Set of tuples satisfying a tagged binary atomic relation. -/
def AtomSet (h : Nat → Nat) (k i j : Nat) (R : α) : α :=
  BInter M (TupleSpaceAux M h k) (M.sUnion (AtomLoops M h k i j R))

 theorem mem_atomSet (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ : Nat → α)
    (i j : Nat) (hi : i < k + 2) (hj : j < k + 2)
    (R : α) :
    M.mem (TupleCodeAux M h ρ k) (AtomSet M h k i j R) ↔
      M.mem (UPair M (NormTag M h i (ρ i)) (NormTag M h j (ρ j))) R := by
  rw [AtomSet, mem_bInter]
  have hTuple : M.mem (TupleCodeAux M h ρ k) (TupleSpaceAux M h k) :=
    (mem_tupleSpaceAux M hExt h k _).mpr ⟨ρ, rfl⟩
  constructor
  · rintro ⟨-, hUnion⟩
    rcases (M.mem_sUnion (AtomLoops M h k i j R)
        (TupleCodeAux M h ρ k)).mp hUnion with ⟨e, heLoop, hte⟩
    rcases (mem_bInter M
        (M.ucomp
          (M.ucomp (ProjAux M h k i) (ULiftIter M (k + 1) R))
          (ProjAux M h k j))
        (FregeOne M) e).mp heLoop with ⟨heComp, heOne⟩
    rcases (mem_fregeOne M hExt e).mp heOne with ⟨s, hes⟩
    have hts : TupleCodeAux M h ρ k = s := by
      rw [hes, M.mem_singleton] at hte
      exact hte
    have heq : e = UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h ρ k) := by
      rw [hes, ← hts]
      exact singleton_eq_upair_self M hExt _
    rw [heq] at heComp
    rcases (mem_ucomp_canonical M hExt
        (M.ucomp (ProjAux M h k i) (ULiftIter M (k + 1) R))
        (ProjAux M h k j)
        (UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h ρ k))).mp heComp with
      ⟨a, b, c, hOut, hInner, hPj⟩
    have hOutEnds := (upair_eq_upair_iff M hExt
      (TupleCodeAux M h ρ k) (TupleCodeAux M h ρ k) a c).mp hOut
    have ha : a = TupleCodeAux M h ρ k := by
      rcases hOutEnds with hs | hs
      · exact hs.1.symm
      · exact hs.2.symm
    have hc : c = TupleCodeAux M h ρ k := by
      rcases hOutEnds with hs | hs
      · exact hs.2.symm
      · exact hs.1.symm
    rw [hc] at hPj
    have hPjComm : M.mem
        (UPair M (TupleCodeAux M h ρ k) b) (ProjAux M h k j) := by
      rw [upair_comm M hExt]
      exact hPj
    have hb : b = IterSingleton M (k + 1) (NormTag M h j (ρ j)) :=
      (mem_projAux M hExt h k ρ j hj b).mp hPjComm
    rw [ha, hb] at hInner
    rcases (mem_ucomp_canonical M hExt
        (ProjAux M h k i) (ULiftIter M (k + 1) R)
        (UPair M (TupleCodeAux M h ρ k)
          (IterSingleton M (k + 1) (NormTag M h j (ρ j))))).mp hInner with
      ⟨p, q, r, hOut2, hPi, hLift⟩
    rcases (mem_uLiftIter_succ M hExt k R (UPair M q r)).mp hLift with
      ⟨u, v, huvR, hqr⟩
    have hqOne : M.mem q (FregeOne M) := by
      rcases (upair_eq_upair_iff M hExt q r
          (IterSingleton M (k + 1) u)
          (IterSingleton M (k + 1) v)).mp hqr with hs | hs
      · rw [hs.1]
        exact iterSingleton_succ_mem_fregeOne M hExt k u
      · rw [hs.1]
        exact iterSingleton_succ_mem_fregeOne M hExt k v
    have hrOne : M.mem r (FregeOne M) := by
      rcases (upair_eq_upair_iff M hExt q r
          (IterSingleton M (k + 1) u)
          (IterSingleton M (k + 1) v)).mp hqr with hs | hs
      · rw [hs.2]
        exact iterSingleton_succ_mem_fregeOne M hExt k v
      · rw [hs.2]
        exact iterSingleton_succ_mem_fregeOne M hExt k u
    have hTupleTwo := tupleCodeAux_two M hExt h ρ k
    have hp : p = TupleCodeAux M h ρ k := by
      rcases (upair_eq_upair_iff M hExt
          (TupleCodeAux M h ρ k)
          (IterSingleton M (k + 1) (NormTag M h j (ρ j))) p r).mp hOut2 with hs | hs
      · exact hs.1.symm
      · have hBad : M.mem (TupleCodeAux M h ρ k) (FregeOne M) := by
          rw [hs.1]
          exact hrOne
        exact False.elim (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
    have hr : r = IterSingleton M (k + 1) (NormTag M h j (ρ j)) := by
      rcases (upair_eq_upair_iff M hExt
          (TupleCodeAux M h ρ k)
          (IterSingleton M (k + 1) (NormTag M h j (ρ j))) p r).mp hOut2 with hs | hs
      · exact hs.2.symm
      · have hBad : M.mem (TupleCodeAux M h ρ k) (FregeOne M) := by
          rw [hs.1]
          exact hrOne
        exact False.elim (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
    rw [hp] at hPi
    have hq : q = IterSingleton M (k + 1) (NormTag M h i (ρ i)) :=
      (mem_projAux M hExt h k ρ i hi q).mp hPi
    rw [hq, hr] at hLift
    exact (mem_uLiftIter_upair M hExt (k + 1) R
      (NormTag M h i (ρ i)) (NormTag M h j (ρ j))).mp hLift
  · intro hR
    constructor
    · exact hTuple
    · apply (M.mem_sUnion (AtomLoops M h k i j R)
        (TupleCodeAux M h ρ k)).mpr
      let e := M.singleton (TupleCodeAux M h ρ k)
      refine ⟨e, ?_, ?_⟩
      · apply (mem_bInter M _ (FregeOne M) e).mpr
        constructor
        · have heq : e = UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h ρ k) :=
            singleton_eq_upair_self M hExt _
          rw [heq]
          apply (mem_ucomp_canonical M hExt
            (M.ucomp (ProjAux M h k i) (ULiftIter M (k + 1) R))
            (ProjAux M h k j) _).mpr
          let ai := IterSingleton M (k + 1) (NormTag M h i (ρ i))
          let aj := IterSingleton M (k + 1) (NormTag M h j (ρ j))
          refine ⟨TupleCodeAux M h ρ k, aj, TupleCodeAux M h ρ k, rfl, ?_, ?_⟩
          · apply (mem_ucomp_canonical M hExt
              (ProjAux M h k i) (ULiftIter M (k + 1) R) _).mpr
            refine ⟨TupleCodeAux M h ρ k, ai, aj, rfl, ?_, ?_⟩
            · exact (mem_projAux M hExt h k ρ i hi ai).mpr rfl
            · exact (mem_uLiftIter_upair M hExt (k + 1) R
                (NormTag M h i (ρ i)) (NormTag M h j (ρ j))).mpr hR
          · have hpj := (mem_projAux M hExt h k ρ j hj aj).mpr rfl
            rw [upair_comm M hExt]
            exact hpj
        · exact (mem_fregeOne M hExt e).mpr
            ⟨TupleCodeAux M h ρ k, rfl⟩
      · exact (M.mem_singleton (TupleCodeAux M h ρ k)
          (TupleCodeAux M h ρ k)).mpr rfl

/-! ## Agreement relations and cylindrification -/

/-- Tuples agreeing at coordinate `i`. -/
def SameCoord (h : Nat → Nat) (k i : Nat) : α :=
  BInter M
    (M.ucomp (ProjAux M h k i) (ProjAux M h k i))
    (TuplePairs M h k)

 theorem mem_sameCoord (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ σ : Nat → α)
    (i : Nat) (hi : i < k + 2) :
    M.mem (UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h σ k))
      (SameCoord M h k i) ↔ ρ i = σ i := by
  rw [SameCoord, mem_bInter]
  have hPairMem : M.mem
      (UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h σ k))
      (TuplePairs M h k) :=
    (mem_derivedUProduct M hExt _ _ _).mpr
      ⟨TupleCodeAux M h ρ k, TupleCodeAux M h σ k,
        (mem_tupleSpaceAux M hExt h k _).mpr ⟨ρ, rfl⟩,
        (mem_tupleSpaceAux M hExt h k _).mpr ⟨σ, rfl⟩, rfl⟩
  constructor
  · rintro ⟨hComp, -⟩
    rcases (mem_ucomp_canonical M hExt
        (ProjAux M h k i) (ProjAux M h k i)
        (UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h σ k))).mp hComp with
      ⟨a, b, c, hOut, hab, hbc⟩
    rcases (upair_eq_upair_iff M hExt
        (TupleCodeAux M h ρ k) (TupleCodeAux M h σ k) a c).mp hOut with hs | hs
    · have ha : a = TupleCodeAux M h ρ k := hs.1.symm
      have hc : c = TupleCodeAux M h σ k := hs.2.symm
      rw [ha] at hab
      have hbρ := (mem_projAux M hExt h k ρ i hi b).mp hab
      have hbc' : M.mem (UPair M (TupleCodeAux M h σ k) b) (ProjAux M h k i) := by
        rw [upair_comm M hExt]
        simpa [hc] using hbc
      have hbσ := (mem_projAux M hExt h k σ i hi b).mp hbc'
      have hRaised :
          IterSingleton M (k + 1) (NormTag M h i (ρ i)) =
          IterSingleton M (k + 1) (NormTag M h i (σ i)) := hbρ.symm.trans hbσ
      have hTag := iterSingleton_injective M (k + 1) hRaised
      exact (normTag_eq_iff M hExt h i i (ρ i) (σ i)).mp hTag |>.2
    · have ha : a = TupleCodeAux M h σ k := hs.2.symm
      have hc : c = TupleCodeAux M h ρ k := hs.1.symm
      rw [ha] at hab
      have hbσ := (mem_projAux M hExt h k σ i hi b).mp hab
      have hbc' : M.mem (UPair M (TupleCodeAux M h ρ k) b) (ProjAux M h k i) := by
        rw [upair_comm M hExt]
        simpa [hc] using hbc
      have hbρ := (mem_projAux M hExt h k ρ i hi b).mp hbc'
      have hRaised :
          IterSingleton M (k + 1) (NormTag M h i (ρ i)) =
          IterSingleton M (k + 1) (NormTag M h i (σ i)) := hbρ.symm.trans hbσ
      have hTag := iterSingleton_injective M (k + 1) hRaised
      exact (normTag_eq_iff M hExt h i i (ρ i) (σ i)).mp hTag |>.2
  · intro hρσ
    constructor
    · apply (mem_ucomp_canonical M hExt
        (ProjAux M h k i) (ProjAux M h k i) _).mpr
      let ai := IterSingleton M (k + 1) (NormTag M h i (ρ i))
      have haiσ : ai = IterSingleton M (k + 1) (NormTag M h i (σ i)) := by
        simpa [ai, hρσ]
      refine ⟨TupleCodeAux M h ρ k, ai, TupleCodeAux M h σ k, rfl, ?_, ?_⟩
      · exact (mem_projAux M hExt h k ρ i hi ai).mpr rfl
      · have hs := (mem_projAux M hExt h k σ i hi ai).mpr haiσ
        rw [upair_comm M hExt]
        exact hs
    · exact hPairMem

/-- Intersect agreement conditions for coordinates `<m`, skipping `skip`. -/
def AgreePrefix (h : Nat → Nat) (k skip : Nat) : Nat → α
  | 0 => TuplePairs M h k
  | m + 1 =>
      if m = skip then AgreePrefix h k skip m
      else BInter M (AgreePrefix h k skip m) (SameCoord M h k m)

 theorem mem_agreePrefix (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip m : Nat) (hm : m ≤ k + 2)
    (ρ σ : Nat → α) :
    M.mem (UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h σ k))
      (AgreePrefix M h k skip m) ↔
      ∀ j, j < m → j ≠ skip → ρ j = σ j := by
  induction m with
  | zero =>
      rw [AgreePrefix]
      constructor
      · intro _ j hj
        exact False.elim (Nat.not_lt_zero j hj)
      · intro _
        exact (mem_derivedUProduct M hExt _ _ _).mpr
          ⟨TupleCodeAux M h ρ k, TupleCodeAux M h σ k,
            (mem_tupleSpaceAux M hExt h k _).mpr ⟨ρ, rfl⟩,
            (mem_tupleSpaceAux M hExt h k _).mpr ⟨σ, rfl⟩, rfl⟩
  | succ m ih =>
      rw [AgreePrefix]
      have hmPrev : m ≤ k + 2 := Nat.le_trans (Nat.le_succ m) hm
      have hmLt : m < k + 2 := Nat.lt_of_succ_le hm
      by_cases hms : m = skip
      · rw [if_pos hms]
        constructor
        · intro hprev j hj hjs
          have hle : j ≤ m := Nat.le_of_lt_succ hj
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact (ih hmPrev).mp hprev j hlt hjs
          · subst j
            exact False.elim (hjs hms)
        · intro hall
          apply (ih hmPrev).mpr
          intro j hj hjs
          exact hall j (Nat.lt_trans hj (Nat.lt_succ_self m)) hjs
      · rw [if_neg hms, mem_bInter]
        constructor
        · rintro ⟨hprev, hsame⟩ j hj hjs
          have hle : j ≤ m := Nat.le_of_lt_succ hj
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact (ih hmPrev).mp hprev j hlt hjs
          · subst j
            exact (mem_sameCoord M hExt h k ρ σ m hmLt).mp hsame
        · intro hall
          constructor
          · apply (ih hmPrev).mpr
            intro j hj hjs
            exact hall j (Nat.lt_trans hj (Nat.lt_succ_self m)) hjs
          · apply (mem_sameCoord M hExt h k ρ σ m hmLt).mpr
            exact hall m (Nat.lt_succ_self m) hms

/-- Agreement in every coordinate except `skip`. -/
def AgreeExcept (h : Nat → Nat) (k skip : Nat) : α :=
  AgreePrefix M h k skip (k + 2)

 theorem mem_agreeExcept (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (ρ σ : Nat → α) :
    M.mem (UPair M (TupleCodeAux M h ρ k) (TupleCodeAux M h σ k))
      (AgreeExcept M h k skip) ↔
      ∀ j, j < k + 2 → j ≠ skip → ρ j = σ j := by
  exact mem_agreePrefix M hExt h k skip (k + 2) (Nat.le_refl _) ρ σ

/-- Cylindrification: close `X` under arbitrary change of coordinate `skip`. -/
def Cyl (h : Nat → Nat) (k skip : Nat) (X : α) : α :=
  BInter M (TupleSpaceAux M h k)
    (M.sUnion
      (BInter M
        (AgreeExcept M h k skip)
        (DerivedUProduct M X (TupleSpaceAux M h k))))

 theorem mem_cyl (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (X : α)
    (hX : ∀ y, M.mem y X → M.mem y (TupleSpaceAux M h k))
    (ρ : Nat → α) :
    M.mem (TupleCodeAux M h ρ k) (Cyl M h k skip X) ↔
      ∃ σ : Nat → α,
        M.mem (TupleCodeAux M h σ k) X ∧
        ∀ j, j < k + 2 → j ≠ skip → ρ j = σ j := by
  rw [Cyl, mem_bInter]
  have hTupleρ := (mem_tupleSpaceAux M hExt h k _).mpr ⟨ρ, rfl⟩
  constructor
  · rintro ⟨-, hUnion⟩
    rcases (M.mem_sUnion _ _).mp hUnion with ⟨e, he, hρe⟩
    rcases (mem_bInter M (AgreeExcept M h k skip)
        (DerivedUProduct M X (TupleSpaceAux M h k)) e).mp he with
      ⟨heAgree, heProd⟩
    rcases (mem_derivedUProduct M hExt X (TupleSpaceAux M h k) e).mp heProd with
      ⟨x, t, hxX, htT, heq⟩
    rcases (mem_tupleSpaceAux M hExt h k x).mp (hX x hxX) with ⟨σ, hxσ⟩
    rcases (mem_tupleSpaceAux M hExt h k t).mp htT with ⟨τ, htτ⟩
    have hρEnds : TupleCodeAux M h ρ k = x ∨ TupleCodeAux M h ρ k = t := by
      rw [heq, mem_upair] at hρe
      exact hρe
    rcases hρEnds with hρx | hρt
    · have hρσ : TupleCodeAux M h ρ k = TupleCodeAux M h σ k := hρx.trans hxσ
      refine ⟨ρ, ?_, ?_⟩
      · rw [hρx]
        exact hxX
      · intro j hj hjs
        rfl
    · have hρτ : TupleCodeAux M h ρ k = TupleCodeAux M h τ k := hρt.trans htτ
      have heAgree' : M.mem
          (UPair M (TupleCodeAux M h σ k) (TupleCodeAux M h ρ k))
          (AgreeExcept M h k skip) := by
        rw [← hxσ, hρt, ← heq]
        exact heAgree
      have hAgree := (mem_agreeExcept M hExt h k skip σ ρ).mp heAgree'
      refine ⟨σ, ?_, ?_⟩
      · rw [← hxσ]
        exact hxX
      · intro j hj hjs
        exact (hAgree j hj hjs).symm
  · rintro ⟨σ, hxσ, hAgree⟩
    constructor
    · exact hTupleρ
    · apply (M.mem_sUnion _ _).mpr
      let e := UPair M (TupleCodeAux M h σ k) (TupleCodeAux M h ρ k)
      refine ⟨e, ?_, ?_⟩
      · apply (mem_bInter M _ _ e).mpr
        constructor
        · exact (mem_agreeExcept M hExt h k skip σ ρ).mpr
            (fun j hj hjs => (hAgree j hj hjs).symm)
        · exact (mem_derivedUProduct M hExt X (TupleSpaceAux M h k) e).mpr
            ⟨TupleCodeAux M h σ k, TupleCodeAux M h ρ k,
              hxσ, hTupleρ, rfl⟩
      · exact (mem_upair M _ _ _).mpr (Or.inr rfl)

/-! ## Formula compiler -/

/-- Native relation used for an atomic formula. -/
def AtomicRel (h : Nat → Nat) : Formula → α
  | .eq i j => EqTagRel M h i j
  | .mem i j => MemTagRel M h i j
  | _ => Empty M

/-- Direct compiler.  `k` means that all syntactic indices are `< k+2`. -/
def Compile (h : Nat → Nat) (k : Nat) : Formula → α
  | .eq i j => AtomSet M h k i j (EqTagRel M h i j)
  | .mem i j => AtomSet M h k i j (MemTagRel M h i j)
  | .neg φ => Diff M (TupleSpaceAux M h k) (Compile h k φ)
  | .conj φ ψ => BInter M (Compile h k φ) (Compile h k ψ)
  | .ex i φ => Cyl M h k i (Compile h k φ)

 theorem compile_subset_tupleSpace (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (φ : Formula) {y : α}
    (hy : M.mem y (Compile M h k φ)) :
    M.mem y (TupleSpaceAux M h k) := by
  induction φ with
  | eq i j => exact (mem_bInter M _ _ y).mp hy |>.1
  | mem i j => exact (mem_bInter M _ _ y).mp hy |>.1
  | neg φ ih => exact (mem_diff M _ _ y).mp hy |>.1
  | conj φ ψ ihφ ihψ =>
      exact ihφ ((mem_bInter M _ _ y).mp hy |>.1)
  | ex i φ ih => exact (mem_bInter M _ _ y).mp hy |>.1

 theorem compile_correct (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (φ : Formula)
    (hVars : VarsLt (k + 2) φ)
    (hStrat : Stratified h φ)
    (ρ : Nat → α) :
    M.mem (TupleCodeAux M h ρ k) (Compile M h k φ) ↔
      Eval M φ ρ := by
  induction φ generalizing ρ with
  | eq i j =>
      rcases hVars with ⟨hi, hj⟩
      rw [Compile, mem_atomSet M hExt h k ρ i j hi hj]
      exact mem_eqTagRel_on_assignment M hExt h ρ i j hStrat
  | mem i j =>
      rcases hVars with ⟨hi, hj⟩
      rw [Compile, mem_atomSet M hExt h k ρ i j hi hj]
      exact mem_memTagRel_on_assignment M hExt h ρ i j hStrat
  | neg φ ih =>
      rw [Compile, mem_diff]
      have hTuple := (mem_tupleSpaceAux M hExt h k _).mpr ⟨ρ, rfl⟩
      have hIH := ih hVars hStrat ρ
      simp [hTuple, Eval, hIH]
  | conj φ ψ ihφ ihψ =>
      rcases hVars with ⟨hvφ, hvψ⟩
      rcases hStrat with ⟨hsφ, hsψ⟩
      rw [Compile, mem_bInter, Eval, ihφ hvφ hsφ ρ, ihψ hvψ hsψ ρ]
  | ex i φ ih =>
      rcases hVars with ⟨hi, hvφ⟩
      rw [Compile, mem_cyl M hExt h k i (Compile M h k φ)
        (fun y hy => compile_subset_tupleSpace M hExt h k φ hy) ρ]
      constructor
      · rintro ⟨σ, hσComp, hAgree⟩
        have hσEval : Eval M φ σ := (ih hvφ hStrat σ).mp hσComp
        refine ⟨σ i, ?_⟩
        apply (eval_congr_of_varsLt M φ (k + 2) σ (Update ρ i (σ i)) hvφ ?_).mp hσEval
        intro j hj
        by_cases hji : j = i
        · subst j
          simp [Update]
        · have hEq := hAgree j hj hji
          simp [Update, hji, hEq]
      · rintro ⟨a, haEval⟩
        let σ := Update ρ i a
        refine ⟨σ, ?_, ?_⟩
        · exact (ih hvφ hStrat σ).mpr haEval
        · intro j hj hji
          simp [σ, Update, hji]

end DirectCompiler
