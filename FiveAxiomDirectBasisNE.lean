/-!
Kernel-checkable semantic development of the first part of
Z. Al-Johar, "Short Axiomatization of Stratified Comprehension".

The structure `FiveAxiomBasis` is the Skolemised form of the five axioms:
Sheffer stroke, singleton, set union, unordered relative composition, and
the unordered-intersection relation.  No extensionality axiom is assumed.

This file proves, rather than postulates, the advertised Boolean operations,
unordered pairing, the universal set, the set of all unordered pairs, and the
paper's construction of a power-set object.
-/

universe u

set_option maxHeartbeats 20000

namespace FiveAxiomBasis

structure Basis (α : Type u) where
  mem : α → α → Prop

  stroke : α → α → α
  mem_stroke : ∀ A B y,
    mem y (stroke A B) ↔ ¬ (mem y A ∧ mem y B)

  singleton : α → α
  mem_singleton : ∀ A y,
    mem y (singleton A) ↔ y = A

  sUnion : α → α
  mem_sUnion : ∀ A y,
    mem y (sUnion A) ↔ ∃ k, mem k A ∧ mem y k

  ucomp : α → α → α
  mem_ucomp : ∀ R S y,
    mem y (ucomp R S) ↔
      ∃ a b c r s,
        (∀ z, mem z y ↔ z = a ∨ z = c) ∧
        mem r R ∧ mem s S ∧
        (∀ z, mem z r ↔ z = a ∨ z = b) ∧
        (∀ z, mem z s ↔ z = b ∨ z = c)

  interRel : α
  mem_interRel : ∀ y,
    mem y interRel ↔
      ∃ a b c,
        (∀ z, mem z y ↔ z = a ∨ z = b) ∧ mem c a ∧ mem c b

variable {α : Type u} (M : Basis α)

def Pair (x a b : α) : Prop :=
  ∀ z, M.mem z x ↔ z = a ∨ z = b

def Intersects (a b : α) : Prop :=
  ∃ z, M.mem z a ∧ M.mem z b

def Compl (A : α) : α := M.stroke A A

def Univ : α := M.stroke M.interRel (Compl M M.interRel)

def BUnion (A B : α) : α :=
  M.stroke (Compl M A) (Compl M B)

def BInter (A B : α) : α :=
  Compl M (BUnion M (Compl M A) (Compl M B))

def Diff (A B : α) : α := BInter M A (Compl M B)

def UPair (a b : α) : α :=
  BUnion M (M.singleton a) (M.singleton b)

def AllUPairs : α := M.ucomp (Univ M) (Univ M)

@[simp] theorem mem_compl (A y : α) :
    M.mem y (Compl M A) ↔ ¬ M.mem y A := by
  rw [Compl, M.mem_stroke]
  constructor
  · intro h hA
    exact h ⟨hA, hA⟩
  · intro h hAA
    exact h hAA.1

@[simp] theorem mem_univ (y : α) : M.mem y (Univ M) := by
  rw [Univ, M.mem_stroke]
  intro h
  exact (mem_compl M M.interRel y).mp h.2 h.1

@[simp] theorem mem_bUnion (A B y : α) :
    M.mem y (BUnion M A B) ↔ M.mem y A ∨ M.mem y B := by
  rw [BUnion, M.mem_stroke, mem_compl, mem_compl]
  constructor
  · intro h
    by_cases hA : M.mem y A
    · exact Or.inl hA
    · by_cases hB : M.mem y B
      · exact Or.inr hB
      · exact False.elim (h ⟨hA, hB⟩)
  · intro h hAB
    cases h with
    | inl hA => exact hAB.1 hA
    | inr hB => exact hAB.2 hB

@[simp] theorem mem_bInter (A B y : α) :
    M.mem y (BInter M A B) ↔ M.mem y A ∧ M.mem y B := by
  rw [BInter, mem_compl, mem_bUnion, mem_compl, mem_compl]
  constructor
  · intro h
    constructor
    · exact Classical.byContradiction (fun hA => h (Or.inl hA))
    · exact Classical.byContradiction (fun hB => h (Or.inr hB))
  · intro h hnot
    cases hnot with
    | inl hnA => exact hnA h.1
    | inr hnB => exact hnB h.2

@[simp] theorem mem_diff (A B y : α) :
    M.mem y (Diff M A B) ↔ M.mem y A ∧ ¬ M.mem y B := by
  rw [Diff, mem_bInter, mem_compl]

@[simp] theorem mem_upair (a b y : α) :
    M.mem y (UPair M a b) ↔ y = a ∨ y = b := by
  rw [UPair, mem_bUnion, M.mem_singleton, M.mem_singleton]

theorem pair_upair (a b : α) : Pair M (UPair M a b) a b := by
  intro z
  exact mem_upair M a b z

@[simp] theorem mem_allUPairs (y : α) :
    M.mem y (AllUPairs M) ↔ ∃ a b, Pair M y a b := by
  rw [AllUPairs, M.mem_ucomp]
  constructor
  · rintro ⟨a, b, c, r, s, hy, -, -, -, -⟩
    exact ⟨a, c, hy⟩
  · rintro ⟨a, c, hy⟩
    let r := UPair M a a
    let s := UPair M a c
    refine ⟨a, a, c, r, s, hy, mem_univ M r, mem_univ M s, ?_, ?_⟩
    · exact pair_upair M a a
    · exact pair_upair M a c

@[simp] theorem mem_interRel_iff (y : α) :
    M.mem y M.interRel ↔
      ∃ a b, Pair M y a b ∧ Intersects M a b := by
  rw [M.mem_interRel]
  constructor
  · rintro ⟨a, b, c, hy, hca, hcb⟩
    exact ⟨a, b, hy, c, hca, hcb⟩
  · rintro ⟨a, b, hy, c, hca, hcb⟩
    exact ⟨a, b, c, hy, hca, hcb⟩

theorem pair_left_mem {x a b : α} (h : Pair M x a b) : M.mem a x := by
  exact (h a).mpr (Or.inl rfl)

theorem pair_right_mem {x a b : α} (h : Pair M x a b) : M.mem b x := by
  exact (h b).mpr (Or.inr rfl)

theorem pair_singleton_forces_left {r a b d : α}
    (hr : Pair M r a b) (hs : ∀ z, M.mem z r ↔ z = d) : a = d := by
  exact (hs a).mp (pair_left_mem M hr)

theorem pair_singleton_forces_right {r a b d : α}
    (hr : Pair M r a b) (hs : ∀ z, M.mem z r ↔ z = d) : b = d := by
  exact (hs b).mp (pair_right_mem M hr)

/-!
The paper's power construction:

  P(A) = (⋃ (({{Aᶜ}} : (V : V)) ∩ {∩}))ᶜ.

The intermediate union is exactly the class of objects intersecting `Aᶜ`.
-/

def HitsComplPairs (A : α) : α :=
  BInter M
    (M.ucomp (M.singleton (M.singleton (Compl M A))) (AllUPairs M))
    M.interRel

def HitsCompl (A : α) : α := M.sUnion (HitsComplPairs M A)

def Power (A : α) : α := Compl M (HitsCompl M A)

theorem mem_left_anchor_comp (A y : α) :
    M.mem y
        (M.ucomp (M.singleton (M.singleton (Compl M A))) (AllUPairs M)) ↔
      ∃ c, Pair M y (Compl M A) c := by
  rw [M.mem_ucomp]
  constructor
  · rintro ⟨a, b, c, r, s, hy, hr, -, hrPair, -⟩
    have hrEq : r = M.singleton (Compl M A) :=
      (M.mem_singleton (M.singleton (Compl M A)) r).mp hr
    have hrs : ∀ z, M.mem z r ↔ z = Compl M A := by
      intro z
      rw [hrEq, M.mem_singleton]
    have ha : a = Compl M A := pair_singleton_forces_left M hrPair hrs
    exact ⟨c, by rw [ha] at hy; exact hy⟩
  · rintro ⟨c, hy⟩
    let d := Compl M A
    let r := M.singleton d
    let s := UPair M d c
    refine ⟨d, d, c, r, s, hy, ?_, ?_, ?_, ?_⟩
    · exact (M.mem_singleton (M.singleton d) r).mpr rfl
    · exact (mem_allUPairs M s).mpr ⟨d, c, pair_upair M d c⟩
    · intro z
      change M.mem z (M.singleton d) ↔ z = d ∨ z = d
      rw [M.mem_singleton]
      constructor
      · intro h
        exact Or.inl h
      · intro h
        cases h with
        | inl hd => exact hd
        | inr hd => exact hd
    · exact pair_upair M d c

theorem mem_hitsComplPairs (A y : α) :
    M.mem y (HitsComplPairs M A) ↔
      ∃ c, Pair M y (Compl M A) c ∧ Intersects M (Compl M A) c := by
  rw [HitsComplPairs, mem_bInter, mem_left_anchor_comp,
    mem_interRel_iff]
  constructor
  · rintro ⟨⟨c, hy⟩, a, b, hyab, z, hza, hzb⟩
    have ha_mem : M.mem a y := pair_left_mem M hyab
    have hb_mem : M.mem b y := pair_right_mem M hyab
    rcases (hy a).mp ha_mem with ha | ha <;>
      rcases (hy b).mp hb_mem with hb | hb
    · have hc_mem : M.mem c y := pair_right_mem M hy
      have hc : c = Compl M A := by
        rcases (hyab c).mp hc_mem with hca | hcb
        · exact hca.trans ha
        · exact hcb.trans hb
      rw [ha] at hza
      rw [hb] at hzb
      exact ⟨c, hy, z, hza, by simpa [hc] using hzb⟩
    · rw [ha] at hza
      rw [hb] at hzb
      exact ⟨c, hy, z, hza, hzb⟩
    · rw [ha] at hza
      rw [hb] at hzb
      exact ⟨c, hy, z, hzb, hza⟩
    · have hd_mem : M.mem (Compl M A) y := pair_left_mem M hy
      have hd : Compl M A = c := by
        rcases (hyab (Compl M A)).mp hd_mem with hda | hdb
        · exact hda.trans ha
        · exact hdb.trans hb
      rw [ha] at hza
      rw [hb] at hzb
      exact ⟨c, hy, z, by simpa [hd] using hza, hzb⟩
  · rintro ⟨c, hy, hi⟩
    refine ⟨⟨c, hy⟩, Compl M A, c, hy, hi⟩

theorem intersects_comm {a b : α} :
    Intersects M a b ↔ Intersects M b a := by
  constructor
  · rintro ⟨z, hza, hzb⟩
    exact ⟨z, hzb, hza⟩
  · rintro ⟨z, hzb, hza⟩
    exact ⟨z, hza, hzb⟩

theorem intersects_self_of {a b : α} (h : Intersects M a b) :
    Intersects M a a := by
  rcases h with ⟨z, hza, -⟩
  exact ⟨z, hza, hza⟩

@[simp] theorem mem_hitsCompl (A x : α) :
    M.mem x (HitsCompl M A) ↔ Intersects M (Compl M A) x := by
  rw [HitsCompl, M.mem_sUnion]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rcases (mem_hitsComplPairs M A y).mp hy with ⟨c, hyPair, hi⟩
    rcases (hyPair x).mp hxy with hx | hx
    · subst x
      exact intersects_self_of M hi
    · subst x
      exact hi
  · intro hi
    let y := UPair M (Compl M A) x
    refine ⟨y, ?_, ?_⟩
    · exact (mem_hitsComplPairs M A y).mpr
        ⟨x, pair_upair M (Compl M A) x, hi⟩
    · exact (mem_upair M (Compl M A) x x).mpr (Or.inr rfl)

@[simp] theorem mem_power (A x : α) :
    M.mem x (Power M A) ↔ ∀ z, M.mem z x → M.mem z A := by
  rw [Power, mem_compl, mem_hitsCompl]
  constructor
  · intro h z hzx
    exact Classical.byContradiction (fun hzA =>
      h ⟨z, (mem_compl M A z).mpr hzA, hzx⟩)
  · intro h hi
    rcases hi with ⟨z, hzAc, hzx⟩
    exact (mem_compl M A z).mp hzAc (h z hzx)

/-! Restricted extensionality for the direct unordered proof.

Only objects known to be nonempty are ever canonicalised in the direct
compiler.  Accordingly we assume extensionality only when the left-hand
object has a member.  If the two objects have the same members, the right-hand
object is then automatically nonempty as well.
-/

def NonemptyExtensional : Prop :=
  ∀ A B : α, (∃ z, M.mem z A) →
    (∀ z, M.mem z A ↔ M.mem z B) → A = B

/-! ## Nonempty-extensional unordered-pair calculus -/

theorem eq_upair_of_pair (hExt : NonemptyExtensional M) {x a b : α}
    (h : Pair M x a b) : x = UPair M a b := by
  apply hExt
  · exact ⟨a, (h a).mpr (Or.inl rfl)⟩
  · intro z
    exact (h z).trans (mem_upair M a b z).symm

@[simp] theorem pair_iff_eq_upair (hExt : NonemptyExtensional M) (x a b : α) :
    Pair M x a b ↔ x = UPair M a b := by
  constructor
  · exact eq_upair_of_pair M hExt
  · intro h
    rw [h]
    exact pair_upair M a b

theorem eq_singleton_of_spec (hExt : NonemptyExtensional M) {x a : α}
    (h : ∀ z, M.mem z x ↔ z = a) : x = M.singleton a := by
  apply hExt
  · exact ⟨a, (h a).mpr rfl⟩
  · intro z
    exact (h z).trans (M.mem_singleton a z).symm

theorem singleton_injective (hExt : NonemptyExtensional M) {a b : α}
    (h : M.singleton a = M.singleton b) : a = b := by
  have ha : M.mem a (M.singleton b) := by
    rw [← h]
    exact (M.mem_singleton a a).mpr rfl
  exact (M.mem_singleton b a).mp ha

@[simp] theorem singleton_eq_upair_self (hExt : NonemptyExtensional M) (a : α) :
    M.singleton a = UPair M a a := by
  apply hExt
  · exact ⟨a, (M.mem_singleton a a).mpr rfl⟩
  · intro z
    rw [M.mem_singleton, mem_upair]
    constructor
    · intro h
      exact Or.inl h
    · intro h
      cases h with
      | inl h => exact h
      | inr h => exact h

@[simp] theorem upair_eq_upair_iff (hExt : NonemptyExtensional M)
    (a b c d : α) :
    UPair M a b = UPair M c d ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha_mem : M.mem a (UPair M c d) := by
      rw [← h]
      exact (mem_upair M a b a).mpr (Or.inl rfl)
    have hb_mem : M.mem b (UPair M c d) := by
      rw [← h]
      exact (mem_upair M a b b).mpr (Or.inr rfl)
    rcases (mem_upair M c d a).mp ha_mem with ha | ha <;>
      rcases (mem_upair M c d b).mp hb_mem with hb | hb
    · have hd_mem : M.mem d (UPair M a b) := by
        rw [h]
        exact (mem_upair M c d d).mpr (Or.inr rfl)
      rcases (mem_upair M a b d).mp hd_mem with hd | hd
      · exact Or.inl ⟨ha, hb.trans (hd.trans ha).symm⟩
      · exact Or.inl ⟨ha, hd.symm⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · have hc_mem : M.mem c (UPair M a b) := by
        rw [h]
        exact (mem_upair M c d c).mpr (Or.inl rfl)
      rcases (mem_upair M a b c).mp hc_mem with hc | hc
      · exact Or.inl ⟨hc.symm, hb⟩
      · exact Or.inl ⟨ha.trans (hc.trans hb).symm, hb⟩
  · intro h
    rcases h with h | h
    · rw [h.1, h.2]
    · apply hExt
      · exact ⟨a, (mem_upair M a b a).mpr (Or.inl rfl)⟩
      · intro z
        rw [mem_upair, mem_upair, h.1, h.2]
        exact or_comm

@[simp] theorem upair_eq_singleton_iff (hExt : NonemptyExtensional M)
    (a b c : α) :
    UPair M a b = M.singleton c ↔ a = c ∧ b = c := by
  rw [singleton_eq_upair_self M hExt, upair_eq_upair_iff M hExt]
  constructor
  · intro h
    cases h with
    | inl h => exact h
    | inr h => exact h
  · intro h
    exact Or.inl h

theorem upair_comm (hExt : NonemptyExtensional M) (a b : α) :
    UPair M a b = UPair M b a :=
  (upair_eq_upair_iff M hExt a b b a).mpr (Or.inr ⟨rfl, rfl⟩)

theorem mem_ucomp_canonical (hExt : NonemptyExtensional M) (R S y : α) :
    M.mem y (M.ucomp R S) ↔
      ∃ a b c,
        y = UPair M a c ∧
        M.mem (UPair M a b) R ∧
        M.mem (UPair M b c) S := by
  rw [M.mem_ucomp]
  constructor
  · rintro ⟨a, b, c, r, s, hy, hr, hs, hrp, hsp⟩
    have hy' : y = UPair M a c := eq_upair_of_pair M hExt hy
    have hr' : r = UPair M a b := eq_upair_of_pair M hExt hrp
    have hs' : s = UPair M b c := eq_upair_of_pair M hExt hsp
    rw [hr'] at hr
    rw [hs'] at hs
    exact ⟨a, b, c, hy', hr, hs⟩
  · rintro ⟨a, b, c, hy, hr, hs⟩
    exact ⟨a, b, c, UPair M a b, UPair M b c,
      by simpa [hy] using pair_upair M a c,
      hr, hs, pair_upair M a b, pair_upair M b c⟩

theorem mem_interRel_canonical (hExt : NonemptyExtensional M) (y : α) :
    M.mem y M.interRel ↔
      ∃ a b, y = UPair M a b ∧ Intersects M a b := by
  rw [mem_interRel_iff]
  constructor
  · rintro ⟨a, b, hy, hi⟩
    exact ⟨a, b, eq_upair_of_pair M hExt hy, hi⟩
  · rintro ⟨a, b, hy, hi⟩
    exact ⟨a, b, by simpa [hy] using pair_upair M a b, hi⟩

/-! ## Consequences of a Frege-one object

The difficult next construction in the paper is a set `One` of all singleton
objects.  The following results isolate its exact specification and verify the
later unordered-product construction conditionally on that specification.
-/

def SingletonClassSpec (oneSet : α) : Prop :=
  ∀ x, M.mem x oneSet ↔ ∃ a, x = M.singleton a

def SingletonPower (oneSet A : α) : α :=
  BInter M (Power M A) oneSet

theorem mem_singletonPower {oneSet : α}
    (hOne : SingletonClassSpec M oneSet) (A x : α) :
    M.mem x (SingletonPower M oneSet A) ↔
      ∃ a, M.mem a A ∧ x = M.singleton a := by
  rw [SingletonPower, mem_bInter, mem_power, hOne]
  constructor
  · rintro ⟨hsub, a, hx⟩
    have ha_mem : M.mem a x := by
      rw [hx, M.mem_singleton]
    exact ⟨a, hsub a ha_mem, hx⟩
  · rintro ⟨a, ha, hx⟩
    constructor
    · intro z hz
      rw [hx, M.mem_singleton] at hz
      rw [hz]
      exact ha
    · exact ⟨a, hx⟩

def Fan (oneSet A : α) : α :=
  M.ucomp (SingletonPower M oneSet A) (Univ M)

theorem mem_fan {oneSet : α} (hExt : NonemptyExtensional M)
    (hOne : SingletonClassSpec M oneSet) (A y : α) :
    M.mem y (Fan M oneSet A) ↔
      ∃ a c, M.mem a A ∧ y = UPair M a c := by
  rw [Fan, mem_ucomp_canonical M hExt]
  constructor
  · rintro ⟨p, q, c, hy, hpq, -⟩
    rcases (mem_singletonPower M hOne A (UPair M p q)).mp hpq with
      ⟨a, ha, hpqa⟩
    have hpq' : p = a ∧ q = a :=
      (upair_eq_singleton_iff M hExt p q a).mp hpqa
    have hy' : y = UPair M a c := by simpa [hpq'.1, hpq'.2] using hy
    exact ⟨a, c, ha, hy'⟩
  · rintro ⟨a, c, ha, hy⟩
    refine ⟨a, a, c, hy, ?_, mem_univ M (UPair M a c)⟩
    exact (mem_singletonPower M hOne A (UPair M a a)).mpr
      ⟨a, ha, (singleton_eq_upair_self M hExt a).symm⟩

def BadOverlap (oneSet A B : α) : α :=
  BInter M
    (Fan M oneSet (BInter M A B))
    (Fan M oneSet (Compl M (BUnion M A B)))

def UProduct (oneSet A B : α) : α :=
  Diff M
    (BInter M (Fan M oneSet A) (Fan M oneSet B))
    (BadOverlap M oneSet A B)

theorem mem_uProduct {oneSet : α} (hExt : NonemptyExtensional M)
    (hOne : SingletonClassSpec M oneSet) (A B y : α) :
    M.mem y (UProduct M oneSet A B) ↔
      ∃ a b,
        M.mem a A ∧ M.mem b B ∧ y = UPair M a b := by
  rw [UProduct, mem_diff, mem_bInter]
  constructor
  · rintro ⟨⟨hfanA, hfanB⟩, hnotBad⟩
    rcases (mem_fan M hExt hOne A y).mp hfanA with ⟨a, c, ha, hy⟩
    rcases (mem_fan M hExt hOne B y).mp hfanB with ⟨b, d, hb, hy'⟩
    have hb_mem_y : M.mem b y := by
      rw [hy', mem_upair]
      exact Or.inl rfl
    rw [hy, mem_upair] at hb_mem_y
    rcases hb_mem_y with hba | hbc
    · have hbA : M.mem a B := by simpa [hba] using hb
      by_cases hcB : M.mem c B
      · exact ⟨a, c, ha, hcB, hy⟩
      · by_cases hcA : M.mem c A
        · exact ⟨c, a, hcA, hbA, hy.trans (upair_comm M hExt a c)⟩
        · apply False.elim
          apply hnotBad
          rw [BadOverlap, mem_bInter]
          constructor
          · apply (mem_fan M hExt hOne (BInter M A B) y).mpr
            exact ⟨a, c, (mem_bInter M A B a).mpr ⟨ha, hbA⟩, hy⟩
          · apply (mem_fan M hExt hOne
              (Compl M (BUnion M A B)) y).mpr
            refine ⟨c, a, ?_, hy.trans (upair_comm M hExt a c)⟩
            apply (mem_compl M (BUnion M A B) c).mpr
            intro hcUnion
            rcases (mem_bUnion M A B c).mp hcUnion with hc | hc
            · exact hcA hc
            · exact hcB hc
    · have hbC : M.mem c B := by simpa [hbc] using hb
      exact ⟨a, c, ha, hbC, hy⟩
  · rintro ⟨a, b, ha, hb, hy⟩
    constructor
    · constructor
      · exact (mem_fan M hExt hOne A y).mpr ⟨a, b, ha, hy⟩
      · exact (mem_fan M hExt hOne B y).mpr
          ⟨b, a, hb, hy.trans (upair_comm M hExt a b)⟩
    · intro hbad
      rw [BadOverlap, mem_bInter] at hbad
      rcases hbad with ⟨hfanInter, hfanOutside⟩
      rcases (mem_fan M hExt hOne
          (Compl M (BUnion M A B)) y).mp hfanOutside with
        ⟨d, f, hd, hyd⟩
      have hd_mem_y : M.mem d y := by
        rw [hyd, mem_upair]
        exact Or.inl rfl
      rw [hy, mem_upair] at hd_mem_y
      have hdOut : ¬ M.mem d (BUnion M A B) :=
        (mem_compl M (BUnion M A B) d).mp hd
      rcases hd_mem_y with hda | hdb
      · apply hdOut
        apply (mem_bUnion M A B d).mpr
        exact Or.inl (by simpa [hda] using ha)
      · apply hdOut
        apply (mem_bUnion M A B d).mpr
        exact Or.inr (by simpa [hdb] using hb)

/-! ## An infinite supply of fresh objects

No Infinity axiom is needed.  Starting with the empty object and repeatedly
taking singletons gives an externally indexed injective sequence.
-/

def Empty : α := Compl M (Univ M)

@[simp] theorem not_mem_empty (x : α) : ¬ M.mem x (Empty M) := by
  intro h
  exact (mem_compl M (Univ M) x).mp h (mem_univ M x)

theorem singleton_injective_basic {a b : α}
    (h : M.singleton a = M.singleton b) : a = b := by
  have ha : M.mem a (M.singleton b) := by
    rw [← h]
    exact (M.mem_singleton a a).mpr rfl
  exact (M.mem_singleton b a).mp ha

def SingletonTower : Nat → α
  | 0 => Empty M
  | n + 1 => M.singleton (SingletonTower n)

theorem tower_zero_ne_succ (n : Nat) :
    SingletonTower M 0 ≠ SingletonTower M (n + 1) := by
  intro h
  have hm : M.mem (SingletonTower M n) (SingletonTower M (n + 1)) := by
    exact (M.mem_singleton (SingletonTower M n) (SingletonTower M n)).mpr rfl
  rw [← h] at hm
  exact not_mem_empty M (SingletonTower M n) hm

theorem tower_injective : ∀ {n m : Nat},
    SingletonTower M n = SingletonTower M m → n = m := by
  intro n
  induction n with
  | zero =>
      intro m h
      cases m with
      | zero => rfl
      | succ m => exact False.elim (tower_zero_ne_succ M m h)
  | succ n ih =>
      intro m h
      cases m with
      | zero => exact False.elim (tower_zero_ne_succ M n h.symm)
      | succ m =>
          exact congrArg Nat.succ (ih (singleton_injective_basic M h))

noncomputable def TowerIndex (x : α) : Nat :=
  by
    classical
    exact if h : ∃ n, SingletonTower M n = x then Classical.choose h else 0

theorem tower_eq_implies_index {n : Nat} {x : α}
    (h : SingletonTower M n = x) : n = TowerIndex M x := by
  unfold TowerIndex
  split
  next hex =>
    exact tower_injective M (h.trans (Classical.choose_spec hex).symm)
  next hn =>
    exact False.elim (hn ⟨n, h⟩)

noncomputable def FreshStart (u v : α) : Nat :=
  Nat.max (TowerIndex M u) (TowerIndex M v) + 1

theorem index_lt_freshStart_left (u v : α) :
    TowerIndex M u < FreshStart M u v := by
  exact Nat.lt_succ_of_le (Nat.le_max_left _ _)

theorem index_lt_freshStart_right (u v : α) :
    TowerIndex M v < FreshStart M u v := by
  exact Nat.lt_succ_of_le (Nat.le_max_right _ _)

theorem tower_fresh_left (u v : α) (k : Nat) :
    SingletonTower M (FreshStart M u v + k) ≠ u := by
  intro h
  have hi : FreshStart M u v + k = TowerIndex M u :=
    tower_eq_implies_index M h
  have hlt : TowerIndex M u < FreshStart M u v + k :=
    Nat.lt_of_lt_of_le (index_lt_freshStart_left M u v)
      (Nat.le_add_right (FreshStart M u v) k)
  exact (Nat.ne_of_gt hlt) hi

theorem tower_fresh_right (u v : α) (k : Nat) :
    SingletonTower M (FreshStart M u v + k) ≠ v := by
  intro h
  have hi : FreshStart M u v + k = TowerIndex M v :=
    tower_eq_implies_index M h
  have hlt : TowerIndex M v < FreshStart M u v + k :=
    Nat.lt_of_lt_of_le (index_lt_freshStart_right M u v)
      (Nat.le_add_right (FreshStart M u v) k)
  exact (Nat.ne_of_gt hlt) hi

theorem tower_offsets_ne (u v : α) {i j : Nat} (hij : i ≠ j) :
    SingletonTower M (FreshStart M u v + i) ≠
      SingletonTower M (FreshStart M u v + j) := by
  intro h
  apply hij
  exact Nat.add_left_cancel (tower_injective M h)

def Triple (a b c : α) : α :=
  BUnion M (M.singleton a) (BUnion M (M.singleton b) (M.singleton c))

@[simp] theorem mem_triple (a b c x : α) :
    M.mem x (Triple M a b c) ↔ x = a ∨ x = b ∨ x = c := by
  rw [Triple, mem_bUnion, M.mem_singleton, mem_bUnion,
    M.mem_singleton, M.mem_singleton]

theorem not_pair_of_three_members {t a b c : α}
    (ha : M.mem a t) (hb : M.mem b t) (hc : M.mem c t)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ M.mem t (AllUPairs M) := by
  intro ht
  rcases (mem_allUPairs M t).mp ht with ⟨p, q, hpq⟩
  rcases (hpq a).mp ha with hap | haq
  · rcases (hpq b).mp hb with hbp | hbq
    · exact hab (hap.trans hbp.symm)
    · rcases (hpq c).mp hc with hcp | hcq
      · exact hac (hap.trans hcp.symm)
      · exact hbc (hbq.trans hcq.symm)
  · rcases (hpq b).mp hb with hbp | hbq
    · rcases (hpq c).mp hc with hcp | hcq
      · exact hbc (hbp.trans hcp.symm)
      · exact hac (haq.trans hcq.symm)
    · exact hab (haq.trans hbq.symm)

theorem triple_not_pair {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ M.mem (Triple M a b c) (AllUPairs M) := by
  apply not_pair_of_three_members M
    ((mem_triple M a b c a).mpr (Or.inl rfl))
    ((mem_triple M a b c b).mpr (Or.inr (Or.inl rfl)))
    ((mem_triple M a b c c).mpr (Or.inr (Or.inr rfl)))
    hab hac hbc

theorem triples_disjoint {a b c d e f : α}
    (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) :
    ¬ Intersects M (Triple M a b c) (Triple M d e f) := by
  rintro ⟨x, hx1, hx2⟩
  rcases (mem_triple M a b c x).mp hx1 with hxa | hxb | hxc
  · rcases (mem_triple M d e f x).mp hx2 with hxd | hxe | hxf
    · exact had (hxa.symm.trans hxd)
    · exact hae (hxa.symm.trans hxe)
    · exact haf (hxa.symm.trans hxf)
  · rcases (mem_triple M d e f x).mp hx2 with hxd | hxe | hxf
    · exact hbd (hxb.symm.trans hxd)
    · exact hbe (hxb.symm.trans hxe)
    · exact hbf (hxb.symm.trans hxf)
  · rcases (mem_triple M d e f x).mp hx2 with hxd | hxe | hxf
    · exact hcd (hxc.symm.trans hxd)
    · exact hce (hxc.symm.trans hxe)
    · exact hcf (hxc.symm.trans hxf)

theorem exists_disjoint_nonpair_separators {u v : α} (huv : u ≠ v) :
    ∃ m n,
      ¬ M.mem m (AllUPairs M) ∧
      ¬ M.mem n (AllUPairs M) ∧
      ¬ Intersects M m n ∧
      M.mem u m ∧ M.mem v n := by
  let N := FreshStart M u v
  let p := SingletonTower M (N + 0)
  let q := SingletonTower M (N + 1)
  let r := SingletonTower M (N + 2)
  let s := SingletonTower M (N + 3)
  let m := Triple M u p q
  let n := Triple M v r s
  have hpu : p ≠ u := by
    exact tower_fresh_left M u v 0
  have hpv : p ≠ v := by
    exact tower_fresh_right M u v 0
  have hqu : q ≠ u := by
    exact tower_fresh_left M u v 1
  have hqv : q ≠ v := by
    exact tower_fresh_right M u v 1
  have hru : r ≠ u := by
    exact tower_fresh_left M u v 2
  have hrv : r ≠ v := by
    exact tower_fresh_right M u v 2
  have hsu : s ≠ u := by
    exact tower_fresh_left M u v 3
  have hsv : s ≠ v := by
    exact tower_fresh_right M u v 3
  have hpq : p ≠ q := by
    exact tower_offsets_ne M u v (by decide : (0 : Nat) ≠ 1)
  have hpr : p ≠ r := by
    exact tower_offsets_ne M u v (by decide : (0 : Nat) ≠ 2)
  have hps : p ≠ s := by
    exact tower_offsets_ne M u v (by decide : (0 : Nat) ≠ 3)
  have hqr : q ≠ r := by
    exact tower_offsets_ne M u v (by decide : (1 : Nat) ≠ 2)
  have hqs : q ≠ s := by
    exact tower_offsets_ne M u v (by decide : (1 : Nat) ≠ 3)
  have hrs : r ≠ s := by
    exact tower_offsets_ne M u v (by decide : (2 : Nat) ≠ 3)
  refine ⟨m, n, ?_, ?_, ?_, ?_, ?_⟩
  · exact triple_not_pair M hpu.symm hqu.symm hpq
  · exact triple_not_pair M hrv.symm hsv.symm hrs
  · exact triples_disjoint M huv hru.symm hsu.symm
      hpv hpr hps hqv hqr hqs
  · exact (mem_triple M u p q u).mpr (Or.inl rfl)
  · exact (mem_triple M v r s v).mpr (Or.inl rfl)

/-! ## The paper's Frege-one construction -/

def PairObj (x : α) : Prop := M.mem x (AllUPairs M)
def NonPairObj (x : α) : Prop := ¬ PairObj M x

def PairPairs : α := BInter M (Power M (AllUPairs M)) (AllUPairs M)
def NonPairPairs : α :=
  BInter M (Power M (Compl M (AllUPairs M))) (AllUPairs M)

theorem mem_pairPairs (hExt : NonemptyExtensional M) (x : α) :
    M.mem x (PairPairs M) ↔
      ∃ a b, x = UPair M a b ∧ PairObj M a ∧ PairObj M b := by
  rw [PairPairs, mem_bInter, mem_power]
  constructor
  · rintro ⟨hsub, hxpair⟩
    rcases (mem_allUPairs M x).mp hxpair with ⟨a, b, hp⟩
    have hx : x = UPair M a b := eq_upair_of_pair M hExt hp
    exact ⟨a, b, hx,
      hsub a (pair_left_mem M hp), hsub b (pair_right_mem M hp)⟩
  · rintro ⟨a, b, hx, ha, hb⟩
    constructor
    · intro z hz
      rw [hx, mem_upair] at hz
      cases hz with
      | inl h => rw [h]; exact ha
      | inr h => rw [h]; exact hb
    · exact (mem_allUPairs M x).mpr
        ⟨a, b, by simpa [hx] using pair_upair M a b⟩

theorem mem_nonPairPairs (hExt : NonemptyExtensional M) (x : α) :
    M.mem x (NonPairPairs M) ↔
      ∃ a b, x = UPair M a b ∧ NonPairObj M a ∧ NonPairObj M b := by
  rw [NonPairPairs, mem_bInter, mem_power]
  constructor
  · rintro ⟨hsub, hxpair⟩
    rcases (mem_allUPairs M x).mp hxpair with ⟨a, b, hp⟩
    have hx : x = UPair M a b := eq_upair_of_pair M hExt hp
    have ha := hsub a (pair_left_mem M hp)
    have hb := hsub b (pair_right_mem M hp)
    exact ⟨a, b, hx,
      (mem_compl M (AllUPairs M) a).mp ha,
      (mem_compl M (AllUPairs M) b).mp hb⟩
  · rintro ⟨a, b, hx, ha, hb⟩
    constructor
    · intro z hz
      apply (mem_compl M (AllUPairs M) z).mpr
      rw [hx, mem_upair] at hz
      cases hz with
      | inl h => rw [h]; exact ha
      | inr h => rw [h]; exact hb
    · exact (mem_allUPairs M x).mpr
        ⟨a, b, by simpa [hx] using pair_upair M a b⟩

theorem mem_nonPairPairs_upair (hExt : NonemptyExtensional M) (a b : α) :
    M.mem (UPair M a b) (NonPairPairs M) ↔
      NonPairObj M a ∧ NonPairObj M b := by
  rw [mem_nonPairPairs M hExt]
  constructor
  · rintro ⟨p, q, hpq, hp, hq⟩
    rcases (upair_eq_upair_iff M hExt a b p q).mp hpq with h | h
    · exact ⟨by simpa [h.1] using hp, by simpa [h.2] using hq⟩
    · exact ⟨by simpa [h.1] using hq, by simpa [h.2] using hp⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, b, rfl, ha, hb⟩

def NonPairFan : α := M.ucomp (NonPairPairs M) (Univ M)
def PairFan : α := M.ucomp (PairPairs M) (Univ M)

theorem mem_nonPairFan (hExt : NonemptyExtensional M) (y : α) :
    M.mem y (NonPairFan M) ↔
      ∃ n c, NonPairObj M n ∧ y = UPair M n c := by
  rw [NonPairFan, mem_ucomp_canonical M hExt]
  constructor
  · rintro ⟨a, b, c, hy, hab, -⟩
    have hnp := (mem_nonPairPairs_upair M hExt a b).mp hab
    exact ⟨a, c, hnp.1, hy⟩
  · rintro ⟨n, c, hn, hy⟩
    exact ⟨n, n, c, hy,
      (mem_nonPairPairs_upair M hExt n n).mpr ⟨hn, hn⟩,
      mem_univ M (UPair M n c)⟩

theorem mem_pairFan (hExt : NonemptyExtensional M) (y : α) :
    M.mem y (PairFan M) ↔
      ∃ p c, PairObj M p ∧ y = UPair M p c := by
  rw [PairFan, mem_ucomp_canonical M hExt]
  constructor
  · rintro ⟨a, b, c, hy, hab, -⟩
    rcases (mem_pairPairs M hExt (UPair M a b)).mp hab with
      ⟨p, q, hpq, hp, hq⟩
    have ha_mem : M.mem a (UPair M p q) := by
      rw [← hpq, mem_upair]
      exact Or.inl rfl
    rcases (mem_upair M p q a).mp ha_mem with hap | haq
    · exact ⟨a, c, by simpa [hap] using hp, hy⟩
    · exact ⟨a, c, by simpa [haq] using hq, hy⟩
  · rintro ⟨p, c, hp, hy⟩
    refine ⟨p, p, c, hy, ?_, mem_univ M (UPair M p c)⟩
    apply (mem_pairPairs M hExt (UPair M p p)).mpr
    exact ⟨p, p, rfl, hp, hp⟩

def MixedPairs : α := BInter M (NonPairFan M) (PairFan M)

theorem mem_mixedPairs (hExt : NonemptyExtensional M) (y : α) :
    M.mem y (MixedPairs M) ↔
      ∃ n p, NonPairObj M n ∧ PairObj M p ∧ y = UPair M n p := by
  rw [MixedPairs, mem_bInter, mem_nonPairFan M hExt, mem_pairFan M hExt]
  constructor
  · rintro ⟨⟨n, c, hn, hy⟩, ⟨p, d, hp, hyp⟩⟩
    have hp_mem : M.mem p y := by
      rw [hyp, mem_upair]
      exact Or.inl rfl
    rw [hy, mem_upair] at hp_mem
    rcases hp_mem with hpn | hpc
    · exact False.elim (hn (by simpa [hpn] using hp))
    · exact ⟨n, p, hn, hp, by simpa [hpc] using hy⟩
  · rintro ⟨n, p, hn, hp, hy⟩
    constructor
    · exact ⟨n, p, hn, hy⟩
    · exact ⟨p, n, hp, hy.trans (upair_comm M hExt n p)⟩

theorem mem_interRel_upair (hExt : NonemptyExtensional M) (a b : α) :
    M.mem (UPair M a b) M.interRel ↔ Intersects M a b := by
  rw [mem_interRel_canonical M hExt]
  constructor
  · rintro ⟨p, q, hpq, hi⟩
    rcases (upair_eq_upair_iff M hExt a b p q).mp hpq with h | h
    · rcases hi with ⟨z, hzp, hzq⟩
      exact ⟨z, by simpa [h.1] using hzp, by simpa [h.2] using hzq⟩
    · rcases hi with ⟨z, hzp, hzq⟩
      refine ⟨z, ?_, ?_⟩
      · rw [h.1]
        exact hzq
      · rw [h.2]
        exact hzp
  · intro hi
    exact ⟨a, b, rfl, hi⟩

def DisjointNonPairPairs : α := Diff M (NonPairPairs M) M.interRel
def MixedIntersectingPairs : α := BInter M (MixedPairs M) M.interRel

theorem mem_disjointNonPairPair (hExt : NonemptyExtensional M) (a b : α) :
    M.mem (UPair M a b) (DisjointNonPairPairs M) ↔
      NonPairObj M a ∧ NonPairObj M b ∧ ¬ Intersects M a b := by
  rw [DisjointNonPairPairs, mem_diff, mem_nonPairPairs_upair M hExt,
    mem_interRel_upair M hExt]
  constructor
  · rintro ⟨⟨ha, hb⟩, hi⟩
    exact ⟨ha, hb, hi⟩
  · rintro ⟨ha, hb, hi⟩
    exact ⟨⟨ha, hb⟩, hi⟩

theorem mem_mixedPairs_upair_of_nonpair_left
    (hExt : NonemptyExtensional M) {a b : α} (ha : NonPairObj M a) :
    M.mem (UPair M a b) (MixedPairs M) ↔ PairObj M b := by
  rw [mem_mixedPairs M hExt]
  constructor
  · rintro ⟨n, p, hn, hp, hnp⟩
    rcases (upair_eq_upair_iff M hExt a b n p).mp hnp with h | h
    · rw [h.2]
      exact hp
    · exact False.elim (ha (by rw [h.1]; exact hp))
  · intro hb
    exact ⟨a, b, ha, hb, rfl⟩

theorem mem_mixedIntersecting_of_nonpair_left
    (hExt : NonemptyExtensional M) {a b : α} (ha : NonPairObj M a) :
    M.mem (UPair M a b) (MixedIntersectingPairs M) ↔
      PairObj M b ∧ Intersects M a b := by
  rw [MixedIntersectingPairs, mem_bInter,
    mem_mixedPairs_upair_of_nonpair_left M hExt ha,
    mem_interRel_upair M hExt]

def FregeWitnessPairs : α :=
  BInter M
    (M.ucomp (DisjointNonPairPairs M) (MixedIntersectingPairs M))
    M.interRel

theorem mem_fregeWitnessPairs (hExt : NonemptyExtensional M) (y : α) :
    M.mem y (FregeWitnessPairs M) ↔
      ∃ m n p,
        NonPairObj M m ∧ NonPairObj M n ∧
        ¬ Intersects M m n ∧ PairObj M p ∧
        Intersects M n p ∧ Intersects M m p ∧
        y = UPair M m p := by
  rw [FregeWitnessPairs, mem_bInter, mem_ucomp_canonical M hExt]
  constructor
  · rintro ⟨⟨m, n, p, hy, hmn, hnp⟩, hyInter⟩
    have hJ := (mem_disjointNonPairPair M hExt m n).mp hmn
    have hI := (mem_mixedIntersecting_of_nonpair_left M hExt hJ.2.1).mp hnp
    have hmp : Intersects M m p := by
      rw [hy, mem_interRel_upair M hExt] at hyInter
      exact hyInter
    exact ⟨m, n, p, hJ.1, hJ.2.1, hJ.2.2,
      hI.1, hI.2, hmp, hy⟩
  · rintro ⟨m, n, p, hm, hn, hmn, hp, hnp, hmp, hy⟩
    constructor
    · exact ⟨m, n, p, hy,
        (mem_disjointNonPairPair M hExt m n).mpr ⟨hm, hn, hmn⟩,
        (mem_mixedIntersecting_of_nonpair_left M hExt hn).mpr ⟨hp, hnp⟩⟩
    · rw [hy, mem_interRel_upair M hExt]
      exact hmp

def GenuineDoubleton (x : α) : Prop :=
  PairObj M x ∧ ¬ ∃ a, x = M.singleton a

def FregeTwo : α :=
  BInter M (M.sUnion (FregeWitnessPairs M)) (AllUPairs M)

theorem mem_fregeTwo (hExt : NonemptyExtensional M) (x : α) :
    M.mem x (FregeTwo M) ↔ GenuineDoubleton M x := by
  rw [FregeTwo, mem_bInter, M.mem_sUnion]
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hxPair⟩
    rcases (mem_fregeWitnessPairs M hExt y).mp hy with
      ⟨m, n, p, hm, hn, hmn, hp, hnp, hmp, hyp⟩
    have hxp : x = p := by
      rw [hyp, mem_upair] at hxy
      rcases hxy with hxm | hxp
      · exact False.elim (hm (by rw [← hxm]; exact hxPair))
      · exact hxp
    refine ⟨hxPair, ?_⟩
    rintro ⟨a, hxa⟩
    have hpa : p = M.singleton a := hxp.symm.trans hxa
    rcases hmp with ⟨z, hzm, hzp⟩
    rcases hnp with ⟨w, hwn, hwp⟩
    have hza : z = a := by
      rw [hpa, M.mem_singleton] at hzp
      exact hzp
    have hwa : w = a := by
      rw [hpa, M.mem_singleton] at hwp
      exact hwp
    apply hmn
    exact ⟨a, by simpa [hza] using hzm, by simpa [hwa] using hwn⟩
  · rintro ⟨hxPair, hxNotSingleton⟩
    rcases (mem_allUPairs M x).mp hxPair with ⟨u, v, huvPair⟩
    have hx : x = UPair M u v := eq_upair_of_pair M hExt huvPair
    have huv : u ≠ v := by
      intro huvEq
      apply hxNotSingleton
      refine ⟨u, ?_⟩
      rw [hx, huvEq]
      exact (singleton_eq_upair_self M hExt v).symm
    rcases exists_disjoint_nonpair_separators M huv with
      ⟨m, n, hm, hn, hmn, hum, hvn⟩
    have hux : M.mem u x := pair_left_mem M huvPair
    have hvx : M.mem v x := pair_right_mem M huvPair
    have hmx : Intersects M m x := ⟨u, hum, hux⟩
    have hnx : Intersects M n x := ⟨v, hvn, hvx⟩
    let y := UPair M m x
    constructor
    · refine ⟨y, ?_, ?_⟩
      · apply (mem_fregeWitnessPairs M hExt y).mpr
        exact ⟨m, n, x, hm, hn, hmn, hxPair,
          hnx, hmx, rfl⟩
      · exact (mem_upair M m x x).mpr (Or.inr rfl)
    · exact hxPair

def FregeOne : α := Diff M (AllUPairs M) (FregeTwo M)

theorem mem_fregeOne (hExt : NonemptyExtensional M) (x : α) :
    M.mem x (FregeOne M) ↔ ∃ a, x = M.singleton a := by
  rw [FregeOne, mem_diff, mem_fregeTwo M hExt]
  constructor
  · rintro ⟨hxPair, hxNotTwo⟩
    exact Classical.byContradiction (fun hxNoSingleton =>
      hxNotTwo ⟨hxPair, hxNoSingleton⟩)
  · rintro ⟨a, hxa⟩
    constructor
    · apply (mem_allUPairs M x).mpr
      refine ⟨a, a, ?_⟩
      rw [hxa]
      intro z
      rw [M.mem_singleton]
      constructor
      · intro h
        exact Or.inl h
      · intro h
        cases h with
        | inl h => exact h
        | inr h => exact h
    · rintro ⟨-, hxNoSingleton⟩
      exact hxNoSingleton ⟨a, hxa⟩

theorem fregeOne_spec (hExt : NonemptyExtensional M) :
    SingletonClassSpec M (FregeOne M) := by
  intro x
  exact mem_fregeOne M hExt x

def DerivedUProduct (A B : α) : α := UProduct M (FregeOne M) A B

theorem mem_derivedUProduct (hExt : NonemptyExtensional M) (A B y : α) :
    M.mem y (DerivedUProduct M A B) ↔
      ∃ a b, M.mem a A ∧ M.mem b B ∧ y = UPair M a b := by
  exact mem_uProduct M hExt (fregeOne_spec M hExt) A B y

/-! ## The unordered membership coding used in the construction of `{cap₁}` -/

def MembershipStar : α :=
  BInter M (DerivedUProduct M (FregeOne M) (Univ M)) M.interRel

theorem mem_membershipStar (hExt : NonemptyExtensional M) (y : α) :
    M.mem y (MembershipStar M) ↔
      ∃ a x, M.mem a x ∧ y = UPair M (M.singleton a) x := by
  rw [MembershipStar, mem_bInter, mem_derivedUProduct M hExt]
  constructor
  · rintro ⟨⟨s, x, hs, -, hy⟩, hyInter⟩
    rcases (fregeOne_spec M hExt s).mp hs with ⟨a, hsa⟩
    have hax : M.mem a x := by
      rw [hy, hsa, mem_interRel_upair M hExt] at hyInter
      rcases hyInter with ⟨z, hzs, hzx⟩
      have hza : z = a := (M.mem_singleton a z).mp hzs
      rw [hza] at hzx
      exact hzx
    exact ⟨a, x, hax, by rw [hy, hsa]⟩
  · rintro ⟨a, x, hax, hy⟩
    constructor
    · exact ⟨M.singleton a, x,
        (fregeOne_spec M hExt (M.singleton a)).mpr ⟨a, rfl⟩,
        mem_univ M x,
        hy⟩
    · rw [hy, mem_interRel_upair M hExt]
      exact ⟨a, (M.mem_singleton a a).mpr rfl, hax⟩

end FiveAxiomBasis
