import DirectCompiler

/-!
# Direct stratified comprehension from the native unordered compiler

This module performs the final extraction.  It freezes every coordinate except
one distinguished comprehension variable, projects that coordinate from the
compiled assignment set, removes the coordinate marker, and lowers the finite
singleton height.  No Kuratowski ordered pair or Holmes ordered-relation
operation is used.
-/

universe u

namespace DirectComprehension

open FiveAxiomBasis
open DirectUnorderedCore
open DirectTags
open DirectTuples
open DirectCompiler

variable {α : Type u} (M : Basis α)

/-! ## Fibres of the assignment space -/

/-- The fibre through `p` in which only coordinate `skip` may vary. -/
def ParamFiber (h : Nat → Nat) (k skip : Nat) (p : Nat → α) : α :=
  Cyl M h k skip (M.singleton (TupleCodeAux M h p k))

@[simp] theorem mem_paramFiber (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (p ρ : Nat → α) :
    M.mem (TupleCodeAux M h ρ k) (ParamFiber M h k skip p) ↔
      ∀ j, j < k + 2 → j ≠ skip → ρ j = p j := by
  rw [ParamFiber, mem_cyl M hExt h k skip
    (M.singleton (TupleCodeAux M h p k))]
  · constructor
    · rintro ⟨σ, hσ, hagree⟩
      have hcode : TupleCodeAux M h σ k = TupleCodeAux M h p k :=
        (M.mem_singleton (TupleCodeAux M h p k)
          (TupleCodeAux M h σ k)).mp hσ
      have hcoords := tupleCodeAux_injective_coords M hExt h k σ p hcode
      intro j hj hjs
      exact (hagree j hj hjs).trans (hcoords j hj)
    · intro hagree
      refine ⟨p, (M.mem_singleton _ _).mpr rfl, ?_⟩
      intro j hj hjs
      exact hagree j hj hjs
  · intro y hy
    have hyEq : y = TupleCodeAux M h p k :=
      (M.mem_singleton (TupleCodeAux M h p k) y).mp hy
    rw [hyEq]
    exact (mem_tupleSpaceAux M hExt h k _).mpr ⟨p, rfl⟩

/-- Compiled satisfying assignments with all parameter coordinates frozen to
    the base assignment `p`; only `skip` is allowed to vary. -/
def Slice (h : Nat → Nat) (k skip : Nat)
    (φ : Formula) (p : Nat → α) : α :=
  BInter M (Compile M h k φ) (ParamFiber M h k skip p)

@[simp] theorem mem_slice (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (φ : Formula) (p ρ : Nat → α)
    (hVars : VarsLt (k + 2) φ)
    (hStrat : Stratified h φ) :
    M.mem (TupleCodeAux M h ρ k) (Slice M h k skip φ p) ↔
      Eval M φ ρ ∧
      ∀ j, j < k + 2 → j ≠ skip → ρ j = p j := by
  rw [Slice, mem_bInter,
    compile_correct M hExt h k φ hVars hStrat ρ,
    mem_paramFiber M hExt h k skip p ρ]

/-- Values occurring in the distinguished coordinate of the parameter slice
    are exactly the witnesses for the original formula with that coordinate
    updated in the base assignment. -/
theorem slice_value_iff (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (φ : Formula) (p : Nat → α)
    (hVars : VarsLt (k + 2) φ)
    (hStrat : Stratified h φ)
    (a : α) :
    (∃ ρ : Nat → α,
        M.mem (TupleCodeAux M h ρ k) (Slice M h k skip φ p) ∧
        ρ skip = a) ↔
      Eval M φ (Update p skip a) := by
  constructor
  · rintro ⟨ρ, hρSlice, hρa⟩
    rcases (mem_slice M hExt h k skip φ p ρ hVars hStrat).mp hρSlice with
      ⟨hEval, hagree⟩
    apply (eval_congr_of_varsLt M φ (k + 2) ρ (Update p skip a)
      hVars ?_).mp hEval
    intro j hj
    by_cases hjs : j = skip
    · subst j
      rw [update_same, hρa]
    · rw [update_ne p a hjs]
      exact hagree j hj hjs
  · intro hEval
    let ρ := Update p skip a
    refine ⟨ρ, ?_, ?_⟩
    · apply (mem_slice M hExt h k skip φ p ρ hVars hStrat).mpr
      constructor
      · exact hEval
      · intro j hj hjs
        exact update_ne p a hjs
    · exact update_same p skip a

/-! ## Projection of one coordinate from an arbitrary tuple set -/

/-- Every element of a positive singleton iteration is a singleton object. -/
theorem mem_singletonIterSet_succ_one (hExt : NonemptyExtensional M)
    (n : Nat) (A y : α)
    (hy : M.mem y (SingletonIterSet M (n + 1) A)) :
    M.mem y (FregeOne M) := by
  rcases (mem_singletonIterSet M hExt (n + 1) A y).mp hy with
    ⟨a, -, hya⟩
  rw [hya]
  exact iterSingleton_succ_mem_fregeOne M hExt n a

/-- Projection edges whose tuple endpoint lies in `X`. -/
def RestrictedProjection (h : Nat → Nat) (k i : Nat) (X : α) : α :=
  BInter M (ProjAux M h k i)
    (DerivedUProduct M X
      (SingletonIterSet M (k + 1) (TagDomain M h i)))

/-- The raised tagged values in coordinate `i` of members of `X`. -/
def RaisedProjection (h : Nat → Nat) (k i : Nat) (X : α) : α :=
  BInter M
    (SingletonIterSet M (k + 1) (TagDomain M h i))
    (M.sUnion (RestrictedProjection M h k i X))

@[simp] theorem mem_raisedProjection (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k i : Nat) (hi : i < k + 2)
    (X : α)
    (hX : ∀ y, M.mem y X → M.mem y (TupleSpaceAux M h k))
    (y : α) :
    M.mem y (RaisedProjection M h k i X) ↔
      ∃ ρ : Nat → α,
        M.mem (TupleCodeAux M h ρ k) X ∧
        y = IterSingleton M (k + 1) (NormTag M h i (ρ i)) := by
  rw [RaisedProjection, mem_bInter]
  constructor
  · rintro ⟨hyTarget, hyUnion⟩
    rcases (M.mem_sUnion _ _).mp hyUnion with ⟨e, heRestr, hye⟩
    rcases (mem_bInter M (ProjAux M h k i)
        (DerivedUProduct M X
          (SingletonIterSet M (k + 1) (TagDomain M h i))) e).mp heRestr with
      ⟨heProj, heProd⟩
    rcases (mem_derivedUProduct M hExt X
        (SingletonIterSet M (k + 1) (TagDomain M h i)) e).mp heProd with
      ⟨x, t, hxX, htTarget, heq⟩
    rcases (mem_tupleSpaceAux M hExt h k x).mp (hX x hxX) with ⟨ρ, hxρ⟩
    have heProj' : M.mem
        (UPair M (TupleCodeAux M h ρ k) t) (ProjAux M h k i) := by
      rw [← hxρ, ← heq]
      exact heProj
    have ht : t = IterSingleton M (k + 1) (NormTag M h i (ρ i)) :=
      (mem_projAux M hExt h k ρ i hi t).mp heProj'
    have hyEnds : y = x ∨ y = t := by
      rw [heq, mem_upair] at hye
      exact hye
    rcases hyEnds with hyx | hyt
    · have hyOne := mem_singletonIterSet_succ_one M hExt k
          (TagDomain M h i) y hyTarget
      have hyTwo : M.mem y (FregeTwo M) := by
        rw [hyx]
        exact tupleSpaceAux_two M hExt h k (hX x hxX)
      exact False.elim (fregeOne_fregeTwo_disjoint M hExt hyOne hyTwo)
    · refine ⟨ρ, ?_, hyt.trans ht⟩
      rw [← hxρ]
      exact hxX
  · rintro ⟨ρ, hρX, rfl⟩
    have htagD := normTag_mem_domain M hExt h i (ρ i)
    have hTarget : M.mem
        (IterSingleton M (k + 1) (NormTag M h i (ρ i)))
        (SingletonIterSet M (k + 1) (TagDomain M h i)) :=
      (mem_singletonIterSet M hExt (k + 1) (TagDomain M h i) _).mpr
        ⟨NormTag M h i (ρ i), htagD, rfl⟩
    constructor
    · exact hTarget
    · apply (M.mem_sUnion _ _).mpr
      let e := UPair M (TupleCodeAux M h ρ k)
        (IterSingleton M (k + 1) (NormTag M h i (ρ i)))
      refine ⟨e, ?_, ?_⟩
      · apply (mem_bInter M (ProjAux M h k i)
          (DerivedUProduct M X
            (SingletonIterSet M (k + 1) (TagDomain M h i))) e).mpr
        constructor
        · exact (mem_projAux M hExt h k ρ i hi _).mpr rfl
        · exact (mem_derivedUProduct M hExt _ _ e).mpr
            ⟨TupleCodeAux M h ρ k,
              IterSingleton M (k + 1) (NormTag M h i (ρ i)),
              hρX, hTarget, rfl⟩
      · exact (mem_upair M _ _ _).mpr (Or.inr rfl)

/-- Lower the uniform tuple-projection height, leaving the tagged values. -/
def TagProjection (h : Nat → Nat) (k i : Nat) (X : α) : α :=
  SUnionIter M (k + 1) (RaisedProjection M h k i X)

@[simp] theorem mem_tagProjection (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k i : Nat) (hi : i < k + 2)
    (X : α)
    (hX : ∀ y, M.mem y X → M.mem y (TupleSpaceAux M h k))
    (t : α) :
    M.mem t (TagProjection M h k i X) ↔
      ∃ ρ : Nat → α,
        M.mem (TupleCodeAux M h ρ k) X ∧
        t = NormTag M h i (ρ i) := by
  rw [TagProjection]
  let P : α → Prop := fun a =>
    ∃ ρ : Nat → α,
      M.mem (TupleCodeAux M h ρ k) X ∧ a = NormTag M h i (ρ i)
  have hSpec : ∀ y, M.mem y (RaisedProjection M h k i X) ↔
      ∃ a, P a ∧ y = IterSingleton M (k + 1) a := by
    intro y
    rw [mem_raisedProjection M hExt h k i hi X hX y]
    constructor
    · rintro ⟨ρ, hρ, hy⟩
      exact ⟨NormTag M h i (ρ i), ⟨ρ, hρ, rfl⟩, hy⟩
    · rintro ⟨a, ⟨ρ, hρ, ha⟩, hy⟩
      exact ⟨ρ, hρ, hy.trans (by rw [ha])⟩
  have hLower := mem_sUnionIter_of_iterSingleton_spec M (k + 1)
      (RaisedProjection M h k i X) P hSpec t
  rw [hLower]

/-! ## Remove the coordinate marker -/

/-- If `A` is a set of tagged values `{q_i,{z}}`, first union it, delete the
    marker `q_i`, and union once more. -/
def StripTags (i : Nat) (A : α) : α :=
  M.sUnion (Diff M (M.sUnion A) (M.singleton (Marker M i)))

/-- Semantic specification of `StripTags`. -/
theorem mem_stripTags_of_spec (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (i : Nat) (A : α) (P : α → Prop)
    (hA : ∀ t, M.mem t A ↔
      ∃ a, P a ∧ t = NormTag M h i a)
    (z : α) :
    M.mem z (StripTags M i A) ↔
      ∃ a, P a ∧ z = IterSingleton M (h i) a := by
  rw [StripTags, M.mem_sUnion]
  constructor
  · rintro ⟨s, hsDiff, hzs⟩
    rcases (mem_diff M (M.sUnion A) (M.singleton (Marker M i)) s).mp hsDiff with
      ⟨hsUnion, hsNotMarker⟩
    rcases (M.mem_sUnion A s).mp hsUnion with ⟨t, htA, hst⟩
    rcases (hA t).mp htA with ⟨a, hPa, hta⟩
    have hsEnds : s = Marker M i ∨
        s = M.singleton (IterSingleton M (h i) a) := by
      rw [hta, NormTag, TagVal, mem_upair] at hst
      exact hst
    rcases hsEnds with hsm | hss
    · have : M.mem s (M.singleton (Marker M i)) := by
        rw [hsm]
        exact (M.mem_singleton _ _).mpr rfl
      exact False.elim (hsNotMarker this)
    · have hz : z = IterSingleton M (h i) a := by
        rw [hss, M.mem_singleton] at hzs
        exact hzs
      exact ⟨a, hPa, hz⟩
  · rintro ⟨a, hPa, rfl⟩
    let s := M.singleton (IterSingleton M (h i) a)
    refine ⟨s, ?_, ?_⟩
    · apply (mem_diff M (M.sUnion A) (M.singleton (Marker M i)) s).mpr
      constructor
      · apply (M.mem_sUnion A s).mpr
        refine ⟨NormTag M h i a, (hA _).mpr ⟨a, hPa, rfl⟩, ?_⟩
        rw [NormTag, TagVal, mem_upair]
        exact Or.inr rfl
      · intro hsMarker
        have hsEq : s = Marker M i :=
          (M.mem_singleton (Marker M i) s).mp hsMarker
        exact marker_ne_singleton M hExt i (IterSingleton M (h i) a)
          hsEq.symm
    · exact (M.mem_singleton _ _).mpr rfl

/-! ## The direct comprehension object -/

/-- The tagged projection of the satisfying parameter slice. -/
def SliceTags (h : Nat → Nat) (k skip : Nat)
    (φ : Formula) (p : Nat → α) : α :=
  TagProjection M h k skip (Slice M h k skip φ p)

/-- Remove the coordinate marker but keep the stratification-height singletons. -/
def RaisedComprehension (h : Nat → Nat) (k skip : Nat)
    (φ : Formula) (p : Nat → α) : α :=
  StripTags M skip (SliceTags M h k skip φ p)

/-- The actual unraised comprehension set. -/
def Comprehension (h : Nat → Nat) (k skip : Nat)
    (φ : Formula) (p : Nat → α) : α :=
  SUnionIter M (h skip) (RaisedComprehension M h k skip φ p)

@[simp] theorem mem_raisedComprehension (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (hskip : skip < k + 2)
    (φ : Formula) (p : Nat → α)
    (hVars : VarsLt (k + 2) φ)
    (hStrat : Stratified h φ)
    (z : α) :
    M.mem z (RaisedComprehension M h k skip φ p) ↔
      ∃ a, Eval M φ (Update p skip a) ∧
        z = IterSingleton M (h skip) a := by
  rw [RaisedComprehension]
  let P : α → Prop := fun a => Eval M φ (Update p skip a)
  apply mem_stripTags_of_spec M hExt h skip (SliceTags M h k skip φ p) P
  intro t
  rw [SliceTags, mem_tagProjection M hExt h k skip hskip
    (Slice M h k skip φ p)]
  · constructor
    · rintro ⟨ρ, hρSlice, ht⟩
      refine ⟨ρ skip, ?_, ht⟩
      exact (slice_value_iff M hExt h k skip φ p hVars hStrat (ρ skip)).mp
        ⟨ρ, hρSlice, rfl⟩
    · rintro ⟨a, hEval, ht⟩
      rcases (slice_value_iff M hExt h k skip φ p hVars hStrat a).mpr hEval with
        ⟨ρ, hρSlice, hρa⟩
      refine ⟨ρ, hρSlice, ?_⟩
      rw [hρa]
      exact ht
  · intro y hy
    exact compile_subset_tupleSpace M hExt h k φ
      ((mem_bInter M _ _ y).mp hy |>.1)

/-- **Direct stratified comprehension theorem.**

For a formula whose variables are among `0,...,k+1`, a reverse-height
stratification `h`, a distinguished variable `skip`, and parameters supplied by
`p`, the explicitly constructed set `Comprehension` contains exactly the
values satisfying the formula after updating that coordinate.
-/
theorem mem_comprehension (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (hskip : skip < k + 2)
    (φ : Formula) (p : Nat → α)
    (hVars : VarsLt (k + 2) φ)
    (hStrat : Stratified h φ)
    (a : α) :
    M.mem a (Comprehension M h k skip φ p) ↔
      Eval M φ (Update p skip a) := by
  rw [Comprehension]
  let P : α → Prop := fun a => Eval M φ (Update p skip a)
  apply mem_sUnionIter_of_iterSingleton_spec M (h skip)
    (RaisedComprehension M h k skip φ p) P
  intro z
  rw [mem_raisedComprehension M hExt h k skip hskip φ p hVars hStrat z]

/-- Existence-form endpoint, convenient for applications. -/
theorem direct_stratified_comprehension (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k skip : Nat) (hskip : skip < k + 2)
    (φ : Formula) (p : Nat → α)
    (hVars : VarsLt (k + 2) φ)
    (hStrat : Stratified h φ) :
    ∃ A : α, ∀ a : α,
      M.mem a A ↔ Eval M φ (Update p skip a) := by
  refine ⟨Comprehension M h k skip φ p, ?_⟩
  intro a
  exact mem_comprehension M hExt h k skip hskip φ p hVars hStrat a

end DirectComprehension
