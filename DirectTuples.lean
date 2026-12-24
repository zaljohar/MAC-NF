import DirectTags

/-!
# Native unordered assignment tuples and projections

An arity parameter `k` represents `k+2` syntactic coordinates.  This avoids
special cases for nullary and unary assignment spaces: a dummy coordinate can
always be added to a finite formula.
-/

universe u

namespace DirectTuples

open FiveAxiomBasis
open DirectUnorderedCore
open DirectTags

variable {α : Type u} (M : Basis α)

 theorem lt_two_cases (i : Nat) (hi : i < 2) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i =>
      cases i with
      | zero => exact Or.inr rfl
      | succ i =>
          have h1 : Nat.succ i < 1 := Nat.lt_of_succ_lt_succ hi
          have h0 : i < 0 := Nat.lt_of_succ_lt_succ h1
          exact False.elim (Nat.not_lt_zero i h0)

/-- `k` means an assignment of arity `k+2`. -/
def Arity (k : Nat) : Nat := k + 2

/-- Canonical code of an assignment. -/
def TupleCodeAux (h : Nat → Nat) (ρ : Nat → α) : Nat → α
  | 0 => UPair M (NormTag M h 0 (ρ 0)) (NormTag M h 1 (ρ 1))
  | k + 1 =>
      UPair M
        (TupleCodeAux h ρ k)
        (IterSingleton M (k + 1) (NormTag M h (k + 2) (ρ (k + 2))))

/-- Set of all canonical assignment codes of arity `k+2`. -/
def TupleSpaceAux (h : Nat → Nat) : Nat → α
  | 0 => DerivedUProduct M (TagDomain M h 0) (TagDomain M h 1)
  | k + 1 =>
      DerivedUProduct M
        (TupleSpaceAux h k)
        (SingletonIterSet M (k + 1) (TagDomain M h (k + 2)))

 theorem tupleCodeAux_congr (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ σ : Nat → α)
    (hρσ : ∀ i, i < k + 2 → ρ i = σ i) :
    TupleCodeAux M h ρ k = TupleCodeAux M h σ k := by
  induction k with
  | zero =>
      have h0 : ρ 0 = σ 0 := hρσ 0 (by decide)
      have h1 : ρ 1 = σ 1 := hρσ 1 (by decide)
      simp [TupleCodeAux, h0, h1]
  | succ k ih =>
      have hOld : ∀ i, i < k + 2 → ρ i = σ i := by
        intro i hi
        apply hρσ i
        exact Nat.lt_trans hi (by
          have hs : k + 2 < (k + 1) + 2 := by
            simpa using Nat.lt_succ_self (k + 2)
          exact hs)
      have hNew : ρ (k + 2) = σ (k + 2) := by
        apply hρσ (k + 2)
        simpa using Nat.lt_succ_self (k + 2)
      simpa [TupleCodeAux, ih hOld, hNew]

 theorem tupleCodeAux_two (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (ρ : Nat → α) (k : Nat) :
    M.mem (TupleCodeAux M h ρ k) (FregeTwo M) := by
  induction k with
  | zero =>
      rw [TupleCodeAux, mem_fregeTwo_upair_iff M hExt]
      intro hEq
      exact (by
        have hTag := (normTag_eq_iff M hExt h 0 1 (ρ 0) (ρ 1)).mp hEq
        exact (by decide : (0 : Nat) ≠ 1) hTag.1)
  | succ k ih =>
      rw [TupleCodeAux, mem_fregeTwo_upair_iff M hExt]
      exact ne_of_fregeTwo_fregeOne M hExt ih
        (iterSingleton_succ_mem_fregeOne M hExt k
          (NormTag M h (k + 2) (ρ (k + 2))))

@[simp] theorem mem_tupleSpaceAux (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (y : α) :
    M.mem y (TupleSpaceAux M h k) ↔
      ∃ ρ : Nat → α, y = TupleCodeAux M h ρ k := by
  induction k generalizing y with
  | zero =>
      rw [TupleSpaceAux, mem_derivedUProduct M hExt]
      constructor
      · rintro ⟨p, q, hp, hq, hy⟩
        rcases (mem_tagDomain M hExt h 0 p).mp hp with ⟨a, hpa⟩
        rcases (mem_tagDomain M hExt h 1 q).mp hq with ⟨b, hqb⟩
        let ρ : Nat → α := fun i => if i = 0 then a else if i = 1 then b else Empty M
        refine ⟨ρ, ?_⟩
        rw [TupleCodeAux, hy, hpa, hqb]
        simp [ρ]
      · rintro ⟨ρ, rfl⟩
        exact ⟨NormTag M h 0 (ρ 0), NormTag M h 1 (ρ 1),
          normTag_mem_domain M hExt h 0 (ρ 0),
          normTag_mem_domain M hExt h 1 (ρ 1), rfl⟩
  | succ k ih =>
      rw [TupleSpaceAux, mem_derivedUProduct M hExt]
      constructor
      · rintro ⟨p, q, hp, hq, hy⟩
        rcases (ih p).mp hp with ⟨ρ, hpρ⟩
        rcases (mem_singletonIterSet M hExt (k + 1)
          (TagDomain M h (k + 2)) q).mp hq with ⟨t, htD, hqt⟩
        rcases (mem_tagDomain M hExt h (k + 2) t).mp htD with ⟨a, hta⟩
        let σ : Nat → α := fun i => if i = k + 2 then a else ρ i
        have hOld : TupleCodeAux M h σ k = TupleCodeAux M h ρ k := by
          apply tupleCodeAux_congr M hExt h k σ ρ
          intro i hi
          simp [σ, Nat.ne_of_lt hi]
        have hNew : σ (k + 2) = a := by simp [σ]
        refine ⟨σ, ?_⟩
        rw [TupleCodeAux, hy, hpρ, hqt, hta, hOld, hNew]
      · rintro ⟨ρ, rfl⟩
        refine ⟨TupleCodeAux M h ρ k,
          IterSingleton M (k + 1) (NormTag M h (k + 2) (ρ (k + 2))),
          (ih _).mpr ⟨ρ, rfl⟩, ?_, rfl⟩
        exact (mem_singletonIterSet M hExt (k + 1)
          (TagDomain M h (k + 2)) _).mpr
          ⟨NormTag M h (k + 2) (ρ (k + 2)),
            normTag_mem_domain M hExt h (k + 2) (ρ (k + 2)), rfl⟩

 theorem tupleSpaceAux_two (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) {y : α}
    (hy : M.mem y (TupleSpaceAux M h k)) :
    M.mem y (FregeTwo M) := by
  rcases (mem_tupleSpaceAux M hExt h k y).mp hy with ⟨ρ, rfl⟩
  exact tupleCodeAux_two M hExt h ρ k

/-! ## Parent relation -/

/-- For a `(k+3)`-coordinate tuple, link it to the singleton of its
    `(k+2)`-coordinate prefix. -/
def ParentAux (h : Nat → Nat) (k : Nat) : α :=
  BInter M
    (DerivedUProduct M
      (TupleSpaceAux M h (k + 1))
      (SingletonIterSet M 1 (TupleSpaceAux M h k)))
    M.interRel

 theorem mem_parentAux_left (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ : Nat → α) (x : α) :
    M.mem (UPair M (TupleCodeAux M h ρ (k + 1)) x)
      (ParentAux M h k) ↔
      x = M.singleton (TupleCodeAux M h ρ k) := by
  rw [ParentAux, mem_bInter, mem_derivedUProduct M hExt,
    mem_interRel_upair M hExt]
  constructor
  · rintro ⟨⟨p, q, hp, hq, hPair⟩, hInter⟩
    have hpTwo := tupleCodeAux_two M hExt h ρ (k + 1)
    have hqOne : M.mem q (FregeOne M) := by
      rcases (mem_singletonIterSet M hExt 1 (TupleSpaceAux M h k) q).mp hq with
        ⟨t, -, hqt⟩
      rw [hqt]
      exact iterSingleton_succ_mem_fregeOne M hExt 0 t
    have hpEq : p = TupleCodeAux M h ρ (k + 1) := by
      rcases (upair_eq_upair_iff M hExt
        (TupleCodeAux M h ρ (k + 1)) x p q).mp hPair with hs | hs
      · exact hs.1.symm
      · have hTupleOne : M.mem (TupleCodeAux M h ρ (k + 1)) (FregeOne M) := by
          rw [hs.1]
          exact hqOne
        exact False.elim (fregeOne_fregeTwo_disjoint M hExt hTupleOne hpTwo)
    have hxq : x = q := by
      rcases (upair_eq_upair_iff M hExt
        (TupleCodeAux M h ρ (k + 1)) x p q).mp hPair with hs | hs
      · exact hs.2
      · have hTupleOne : M.mem (TupleCodeAux M h ρ (k + 1)) (FregeOne M) := by
          rw [hs.1]
          exact hqOne
        exact False.elim (fregeOne_fregeTwo_disjoint M hExt hTupleOne hpTwo)
    rcases (mem_singletonIterSet M hExt 1 (TupleSpaceAux M h k) x).mp
        (by simpa [← hxq] using hq) with ⟨t, htSpace, hxt⟩
    rcases (mem_tupleSpaceAux M hExt h k t).mp htSpace with ⟨σ, htσ⟩
    rw [hxt, IterSingleton] at hInter
    rcases hInter with ⟨z, hzTuple, hzSingle⟩
    have hzt : z = t := (M.mem_singleton t z).mp hzSingle
    rw [hzt] at hzTuple
    rw [TupleCodeAux, mem_upair] at hzTuple
    rcases hzTuple with hPrefix | hNew
    · have htPrefix : t = TupleCodeAux M h ρ k := hPrefix
      rw [hxt, htPrefix]
      rfl
    · have htTwo : M.mem t (FregeTwo M) := tupleSpaceAux_two M hExt h k htSpace
      have hNewOne : M.mem
          (IterSingleton M (k + 1)
            (NormTag M h (k + 2) (ρ (k + 2))))
          (FregeOne M) :=
        iterSingleton_succ_mem_fregeOne M hExt k
          (NormTag M h (k + 2) (ρ (k + 2)))
      have htOne : M.mem t (FregeOne M) := by rw [hNew]; exact hNewOne
      exact False.elim (fregeOne_fregeTwo_disjoint M hExt htOne htTwo)
  · intro hx
    subst x
    constructor
    · exact ⟨TupleCodeAux M h ρ (k + 1),
        M.singleton (TupleCodeAux M h ρ k),
        (mem_tupleSpaceAux M hExt h (k + 1) _).mpr ⟨ρ, rfl⟩,
        (mem_singletonIterSet M hExt 1 (TupleSpaceAux M h k) _).mpr
          ⟨TupleCodeAux M h ρ k,
            (mem_tupleSpaceAux M hExt h k _).mpr ⟨ρ, rfl⟩, rfl⟩,
        rfl⟩
    · refine ⟨TupleCodeAux M h ρ k, ?_, ?_⟩
      · rw [TupleCodeAux, mem_upair]
        exact Or.inl rfl
      · exact (M.mem_singleton _ _).mpr rfl

/-! ## Native coordinate projections -/

/-- Projection relation for coordinate `i` from tuples of arity `k+2`.
    Its other endpoint is raised by `k+1`, uniformly for every coordinate. -/
def ProjAux (h : Nat → Nat) : Nat → Nat → α
  | 0, i =>
      BInter M
        (DerivedUProduct M
          (TupleSpaceAux M h 0)
          (SingletonIterSet M 1 (TagDomain M h i)))
        M.interRel
  | k + 1, i =>
      if hi : i = k + 2 then
        BInter M
          (DerivedUProduct M
            (TupleSpaceAux M h (k + 1))
            (SingletonIterSet M (k + 2) (TagDomain M h (k + 2))))
          M.interRel
      else
        M.ucomp (ParentAux M h k) (ULift M (ProjAux h k i))

/-! Base projections (arity 2). -/

 theorem mem_projAux_zero (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (ρ : Nat → α) (i : Nat) (hi : i < 2) (x : α) :
    M.mem (UPair M (TupleCodeAux M h ρ 0) x) (ProjAux M h 0 i) ↔
      x = IterSingleton M 1 (NormTag M h i (ρ i)) := by
  rw [ProjAux, mem_bInter, mem_derivedUProduct M hExt,
    mem_interRel_upair M hExt]
  rcases lt_two_cases i hi with rfl | rfl
  · constructor
    · rintro ⟨⟨p, q, hp, hq, hPair⟩, hInter⟩
      rcases (mem_singletonIterSet M hExt 1 (TagDomain M h 0) q).mp hq with
        ⟨t, htD, hqt⟩
      rcases (mem_tagDomain M hExt h 0 t).mp htD with ⟨a, hta⟩
      have hTupleTwo := tupleCodeAux_two M hExt h ρ 0
      have hqOne : M.mem q (FregeOne M) := by
        rw [hqt]
        exact iterSingleton_succ_mem_fregeOne M hExt 0 t
      have hxq : x = q := by
        rcases (upair_eq_upair_iff M hExt (TupleCodeAux M h ρ 0) x p q).mp hPair with hs | hs
        · exact hs.2
        · have hBad : M.mem (TupleCodeAux M h ρ 0) (FregeOne M) := by rw [hs.1]; exact hqOne
          exact False.elim (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
      rw [TupleCodeAux, hxq, hqt, IterSingleton] at hInter
      rcases hInter with ⟨z, hzTuple, hzSingle⟩
      have hzt : z = t := (M.mem_singleton t z).mp hzSingle
      rw [hzt, mem_upair] at hzTuple
      rcases hzTuple with hz0 | hz1
      · have hEq : NormTag M h 0 (ρ 0) = NormTag M h 0 a := hz0.symm.trans hta
        have ha : ρ 0 = a := (normTag_eq_iff M hExt h 0 0 _ _).mp hEq |>.2
        rw [hxq, hqt, hta, ← ha]
      · have hEq : NormTag M h 1 (ρ 1) = NormTag M h 0 a := hz1.symm.trans hta
        exact False.elim ((by decide : (1 : Nat) ≠ 0)
          ((normTag_eq_iff M hExt h 1 0 _ _).mp hEq |>.1))
    · intro hx
      subst x
      constructor
      · exact ⟨TupleCodeAux M h ρ 0,
          IterSingleton M 1 (NormTag M h 0 (ρ 0)),
          (mem_tupleSpaceAux M hExt h 0 _).mpr ⟨ρ, rfl⟩,
          (mem_singletonIterSet M hExt 1 (TagDomain M h 0) _).mpr
            ⟨NormTag M h 0 (ρ 0), normTag_mem_domain M hExt h 0 (ρ 0), rfl⟩,
          rfl⟩
      · refine ⟨NormTag M h 0 (ρ 0), ?_, ?_⟩
        · rw [TupleCodeAux, mem_upair]
          exact Or.inl rfl
        · exact (M.mem_singleton _ _).mpr rfl
  · constructor
    · rintro ⟨⟨p, q, hp, hq, hPair⟩, hInter⟩
      rcases (mem_singletonIterSet M hExt 1 (TagDomain M h 1) q).mp hq with
        ⟨t, htD, hqt⟩
      rcases (mem_tagDomain M hExt h 1 t).mp htD with ⟨a, hta⟩
      have hTupleTwo := tupleCodeAux_two M hExt h ρ 0
      have hqOne : M.mem q (FregeOne M) := by
        rw [hqt]
        exact iterSingleton_succ_mem_fregeOne M hExt 0 t
      have hxq : x = q := by
        rcases (upair_eq_upair_iff M hExt (TupleCodeAux M h ρ 0) x p q).mp hPair with hs | hs
        · exact hs.2
        · have hBad : M.mem (TupleCodeAux M h ρ 0) (FregeOne M) := by rw [hs.1]; exact hqOne
          exact False.elim (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
      rw [TupleCodeAux, hxq, hqt, IterSingleton] at hInter
      rcases hInter with ⟨z, hzTuple, hzSingle⟩
      have hzt : z = t := (M.mem_singleton t z).mp hzSingle
      rw [hzt, mem_upair] at hzTuple
      rcases hzTuple with hz0 | hz1
      · have hEq : NormTag M h 0 (ρ 0) = NormTag M h 1 a := hz0.symm.trans hta
        exact False.elim ((by decide : (0 : Nat) ≠ 1)
          ((normTag_eq_iff M hExt h 0 1 _ _).mp hEq |>.1))
      · have hEq : NormTag M h 1 (ρ 1) = NormTag M h 1 a := hz1.symm.trans hta
        have ha : ρ 1 = a := (normTag_eq_iff M hExt h 1 1 _ _).mp hEq |>.2
        rw [hxq, hqt, hta, ← ha]
    · intro hx
      subst x
      constructor
      · exact ⟨TupleCodeAux M h ρ 0,
          IterSingleton M 1 (NormTag M h 1 (ρ 1)),
          (mem_tupleSpaceAux M hExt h 0 _).mpr ⟨ρ, rfl⟩,
          (mem_singletonIterSet M hExt 1 (TagDomain M h 1) _).mpr
            ⟨NormTag M h 1 (ρ 1), normTag_mem_domain M hExt h 1 (ρ 1), rfl⟩,
          rfl⟩
      · refine ⟨NormTag M h 1 (ρ 1), ?_, ?_⟩
        · rw [TupleCodeAux, mem_upair]
          exact Or.inr rfl
        · exact (M.mem_singleton _ _).mpr rfl

 theorem lt_old_of_lt_new_ne_top {i k : Nat}
    (hi : i < (k + 1) + 2) (hne : i ≠ k + 2) : i < k + 2 := by
  have hle : i ≤ k + 2 := by
    apply Nat.le_of_lt_succ
    simpa using hi
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exact False.elim (hne heq)

 theorem mem_projAux (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ : Nat → α)
    (i : Nat) (hi : i < k + 2) (x : α) :
    M.mem (UPair M (TupleCodeAux M h ρ k) x) (ProjAux M h k i) ↔
      x = IterSingleton M (k + 1) (NormTag M h i (ρ i)) := by
  induction k generalizing i x with
  | zero =>
      exact mem_projAux_zero M hExt h ρ i hi x
  | succ k ih =>
      rw [ProjAux]
      by_cases htop : i = k + 2
      · rw [dif_pos htop]
        subst i
        rw [mem_bInter, mem_derivedUProduct M hExt,
          mem_interRel_upair M hExt]
        constructor
        · rintro ⟨⟨p, q, hp, hq, hPair⟩, hInter⟩
          rcases (mem_singletonIterSet M hExt (k + 2)
              (TagDomain M h (k + 2)) q).mp hq with
            ⟨t, htD, hqt⟩
          rcases (mem_tagDomain M hExt h (k + 2) t).mp htD with
            ⟨a, hta⟩
          have hTupleTwo := tupleCodeAux_two M hExt h ρ (k + 1)
          have hqOne : M.mem q (FregeOne M) := by
            rw [hqt]
            have hs : k + 2 = (k + 1) + 1 := by rfl
            rw [hs]
            exact iterSingleton_succ_mem_fregeOne M hExt (k + 1) t
          have hxq : x = q := by
            rcases (upair_eq_upair_iff M hExt
                (TupleCodeAux M h ρ (k + 1)) x p q).mp hPair with hs | hs
            · exact hs.2
            · have hBad : M.mem (TupleCodeAux M h ρ (k + 1))
                  (FregeOne M) := by
                rw [hs.1]
                exact hqOne
              exact False.elim
                (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
          rw [hxq, hqt] at hInter
          rcases hInter with ⟨z, hzTuple, hzTarget⟩
          have hs : k + 2 = (k + 1) + 1 := by rfl
          rw [hs, IterSingleton, M.mem_singleton] at hzTarget
          rw [TupleCodeAux, mem_upair] at hzTuple
          rcases hzTuple with hzPrefix | hzNew
          · have hzOne : M.mem z (FregeOne M) := by
              rw [hzTarget]
              exact iterSingleton_succ_mem_fregeOne M hExt k t
            have hzTwo : M.mem z (FregeTwo M) := by
              rw [hzPrefix]
              exact tupleCodeAux_two M hExt h ρ k
            exact False.elim
              (fregeOne_fregeTwo_disjoint M hExt hzOne hzTwo)
          · have hRaised :
                IterSingleton M (k + 1) t =
                  IterSingleton M (k + 1)
                    (NormTag M h (k + 2) (ρ (k + 2))) :=
              hzTarget.symm.trans hzNew
            have htEq : t = NormTag M h (k + 2) (ρ (k + 2)) :=
              iterSingleton_injective M (k + 1) hRaised
            rw [hta] at htEq
            have ha : a = ρ (k + 2) :=
              (normTag_eq_iff M hExt h (k + 2) (k + 2) a (ρ (k + 2))).mp htEq |>.2
            rw [hxq, hqt, hta, ha]
        · intro hx
          subst x
          constructor
          · have hsIdx : (k + 1) + 1 = k + 2 := by rfl
            rw [hsIdx]
            exact ⟨TupleCodeAux M h ρ (k + 1),
              IterSingleton M (k + 2)
                (NormTag M h (k + 2) (ρ (k + 2))),
              (mem_tupleSpaceAux M hExt h (k + 1) _).mpr ⟨ρ, rfl⟩,
              (mem_singletonIterSet M hExt (k + 2)
                (TagDomain M h (k + 2)) _).mpr
                ⟨NormTag M h (k + 2) (ρ (k + 2)),
                  normTag_mem_domain M hExt h (k + 2) (ρ (k + 2)), rfl⟩,
              rfl⟩
          · refine ⟨IterSingleton M (k + 1)
                (NormTag M h (k + 2) (ρ (k + 2))), ?_, ?_⟩
            · rw [TupleCodeAux, mem_upair]
              exact Or.inr rfl
            · rw [iterSingleton_succ]
              exact (M.mem_singleton _ _).mpr rfl
      · rw [dif_neg htop]
        have hiOld : i < k + 2 := lt_old_of_lt_new_ne_top hi htop
        constructor
        · intro hComp
          rcases (mem_ucomp_canonical M hExt
              (ParentAux M h k) (ULift M (ProjAux M h k i))
              (UPair M (TupleCodeAux M h ρ (k + 1)) x)).mp hComp with
            ⟨a, b, c, hOut, hParent, hLift⟩
          rcases (mem_uLift M hExt (ProjAux M h k i) (UPair M b c)).mp hLift with
            ⟨u, v, huvProj, hbc⟩
          have hbcEnds := (upair_eq_upair_iff M hExt b c
              (M.singleton u) (M.singleton v)).mp hbc
          have hbOne : M.mem b (FregeOne M) := by
            rcases hbcEnds with hs | hs
            · rw [hs.1]
              exact (mem_fregeOne M hExt _).mpr ⟨u, rfl⟩
            · rw [hs.1]
              exact (mem_fregeOne M hExt _).mpr ⟨v, rfl⟩
          have hcOne : M.mem c (FregeOne M) := by
            rcases hbcEnds with hs | hs
            · rw [hs.2]
              exact (mem_fregeOne M hExt _).mpr ⟨v, rfl⟩
            · rw [hs.2]
              exact (mem_fregeOne M hExt _).mpr ⟨u, rfl⟩
          have hTupleTwo := tupleCodeAux_two M hExt h ρ (k + 1)
          have ha : a = TupleCodeAux M h ρ (k + 1) := by
            rcases (upair_eq_upair_iff M hExt
                (TupleCodeAux M h ρ (k + 1)) x a c).mp hOut with hs | hs
            · exact hs.1.symm
            · have hBad : M.mem (TupleCodeAux M h ρ (k + 1))
                  (FregeOne M) := by rw [hs.1]; exact hcOne
              exact False.elim
                (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
          have hxc : x = c := by
            rcases (upair_eq_upair_iff M hExt
                (TupleCodeAux M h ρ (k + 1)) x a c).mp hOut with hs | hs
            · exact hs.2
            · have hBad : M.mem (TupleCodeAux M h ρ (k + 1))
                  (FregeOne M) := by rw [hs.1]; exact hcOne
              exact False.elim
                (fregeOne_fregeTwo_disjoint M hExt hBad hTupleTwo)
          rw [ha] at hParent
          have hb : b = M.singleton (TupleCodeAux M h ρ k) :=
            (mem_parentAux_left M hExt h k ρ b).mp hParent
          rcases hbcEnds with hs | hs
          · have huPrefix : u = TupleCodeAux M h ρ k :=
              singleton_injective_basic M (hs.1.symm.trans hb)
            rw [huPrefix] at huvProj
            have hv := (ih i hiOld v).mp huvProj
            rw [hxc, hs.2, hv]
            rfl
          · have hvPrefix : v = TupleCodeAux M h ρ k :=
              singleton_injective_basic M (hs.1.symm.trans hb)
            have hProjComm : M.mem (UPair M (TupleCodeAux M h ρ k) u)
                (ProjAux M h k i) := by
              rw [← hvPrefix, upair_comm M hExt]
              exact huvProj
            have hu := (ih i hiOld u).mp hProjComm
            rw [hxc, hs.2, hu]
            rfl
        · intro hx
          subst x
          apply (mem_ucomp_canonical M hExt
            (ParentAux M h k) (ULift M (ProjAux M h k i)) _).mpr
          refine ⟨TupleCodeAux M h ρ (k + 1),
            M.singleton (TupleCodeAux M h ρ k),
            IterSingleton M (k + 2) (NormTag M h i (ρ i)), rfl, ?_, ?_⟩
          · exact (mem_parentAux_left M hExt h k ρ _).mpr rfl
          · apply (mem_uLift M hExt (ProjAux M h k i) _).mpr
            refine ⟨TupleCodeAux M h ρ k,
              IterSingleton M (k + 1) (NormTag M h i (ρ i)), ?_, ?_⟩
            · exact (ih i hiOld _).mpr rfl
            · rfl


/-! ## Coordinate injectivity of the unordered tuple code -/

/-- Equality of tuple codes forces equality of every represented coordinate.

This is proved from the native unordered projections, not from an ordered-pair
injectivity theorem.  It is the key fact used when parameters are frozen in the
final comprehension extraction. -/
theorem tupleCodeAux_injective_coords (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ σ : Nat → α)
    (hcode : TupleCodeAux M h ρ k = TupleCodeAux M h σ k) :
    ∀ i, i < k + 2 → ρ i = σ i := by
  intro i hi
  let xr := IterSingleton M (k + 1) (NormTag M h i (ρ i))
  have hρ : M.mem (UPair M (TupleCodeAux M h ρ k) xr)
      (ProjAux M h k i) :=
    (mem_projAux M hExt h k ρ i hi xr).mpr rfl
  have hσedge : M.mem (UPair M (TupleCodeAux M h σ k) xr)
      (ProjAux M h k i) := by
    rw [← hcode]
    exact hρ
  have hraised :
      xr = IterSingleton M (k + 1) (NormTag M h i (σ i)) :=
    (mem_projAux M hExt h k σ i hi xr).mp hσedge
  have htag : NormTag M h i (ρ i) = NormTag M h i (σ i) :=
    iterSingleton_injective M (k + 1) hraised
  exact (normTag_eq_iff M hExt h i i (ρ i) (σ i)).mp htag |>.2

/-- Full extensional equality of assignments on the represented finite arity. -/
theorem tupleCodeAux_eq_iff (hExt : NonemptyExtensional M)
    (h : Nat → Nat) (k : Nat) (ρ σ : Nat → α) :
    TupleCodeAux M h ρ k = TupleCodeAux M h σ k ↔
      ∀ i, i < k + 2 → ρ i = σ i := by
  constructor
  · exact tupleCodeAux_injective_coords M hExt h k ρ σ
  · intro hagree
    exact tupleCodeAux_congr M hExt h k ρ σ hagree

end DirectTuples

