import MacLane
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# A small model of the pure Mac Lane axioms with Rank

The domain is a copy in Type 0 of the elements of V_(ω + ω). The copy
uses smallness of the collection of elements of an individual ZFSet.
For each ordinal α below the bound, the internal set of all V_β with
β ≤ α witnesses the project's subhierarchy condition. Its union clause
is proved for every internal subfamily without a greatest member,
including the empty family.

This is an external model construction in Lean's metatheory. It gives
no arithmetized proof transformation between object theories.
-/

noncomputable section

namespace ExactMac
namespace Cumulative

open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa

def bound : Ordinal.{0} := Ordinal.omega0 + Ordinal.omega0

theorem omega_lt_bound : Ordinal.omega0 < bound :=
  lt_add_of_pos_right _ Ordinal.omega0_pos

theorem zero_lt_bound : (0 : Ordinal.{0}) < bound :=
  Ordinal.omega0_pos.trans omega_lt_bound

theorem step_lt {a : Ordinal.{0}} (h : a < bound) : Order.succ a < bound :=
  (Ordinal.isSuccLimit_add Ordinal.omega0 Ordinal.isSuccLimit_omega0).succ_lt h

abbrev Raw : Type 1 := ↥(ZFSet.vonNeumann bound)
abbrev Carrier : Type := Shrink.{0} Raw

def decode (x : Carrier) : ZFSet.{0} :=
  ((equivShrink.{0} Raw).symm x).val

def encode (z : ZFSet.{0}) (hz : ZFSet.rank z < bound) : Carrier :=
  equivShrink.{0} Raw ⟨z, ZFSet.mem_vonNeumann.mpr hz⟩

theorem decode_encode (z : ZFSet.{0}) (hz : ZFSet.rank z < bound) :
    decode (encode z hz) = z := by
  unfold decode encode
  rw [Equiv.symm_apply_apply]

theorem decode_inj : Function.Injective decode := by
  intro x y e
  apply (equivShrink.{0} Raw).symm.injective
  exact Subtype.ext e

def E (x y : Carrier) : Prop := decode x ∈ decode y
def ht (x : Carrier) : Ordinal.{0} := ZFSet.rank (decode x)

theorem membership_wf : WellFounded E :=
  InvImage.wf decode ZFSet.mem_wf

theorem ht_lt (x : Carrier) : ht x < bound :=
  ZFSet.mem_vonNeumann.mp ((equivShrink.{0} Raw).symm x).property

theorem lower {x y : Carrier} (h : E x y) : ht x < ht y :=
  ZFSet.rank_lt_of_mem h

theorem lift_member {y : Carrier} {z : ZFSet.{0}} (hz : z ∈ decode y) :
    ∃ x : Carrier, decode x = z := by
  have h := (ZFSet.rank_lt_of_mem hz).trans (ht_lt y)
  exact ⟨encode z h, decode_encode z h⟩

theorem included (x y : Carrier) : Included E x y ↔ decode x ⊆ decode y := by
  constructor
  · intro h z hz
    obtain ⟨u, hu⟩ := lift_member hz
    subst z
    exact h u hz
  · intro h z hz
    exact h hz

theorem extensionality : Extensional E := by
  intro x y h
  apply decode_inj
  apply ZFSet.ext
  intro z
  constructor
  · intro hx
    obtain ⟨w, hw⟩ := lift_member hx
    subst z
    exact (h w).mp hx
  · intro hy
    obtain ⟨w, hw⟩ := lift_member hy
    subst z
    exact (h w).mpr hy

theorem pairs : HasPairs E := by
  intro x y
  have h : ZFSet.rank ({decode x, decode y} : ZFSet.{0}) < bound := by
    rw [ZFSet.rank_pair]
    exact max_lt (step_lt (ht_lt x)) (step_lt (ht_lt y))
  refine ⟨encode _ h, ?_⟩
  intro z
  unfold E
  simp only [decode_encode, ZFSet.mem_pair, decode_inj.eq_iff]

theorem unions : HasUnions E := by
  intro a
  have h : ZFSet.rank (ZFSet.sUnion (decode a)) < bound :=
    (ZFSet.rank_sUnion_le _).trans_lt (ht_lt a)
  refine ⟨encode _ h, ?_⟩
  intro z
  unfold E
  rw [decode_encode, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨u, hu⟩ := lift_member hw
    subst w
    exact ⟨u, hw, hzw⟩
  · rintro ⟨u, hu, hzu⟩
    exact ⟨decode u, hu, hzu⟩

theorem powers : HasPowerSets E := by
  intro a
  have h : ZFSet.rank (ZFSet.powerset (decode a)) < bound := by
    rw [ZFSet.rank_powerset]
    exact step_lt (ht_lt a)
  refine ⟨encode _ h, ?_⟩
  intro z
  change decode z ∈ decode (encode _ h) ↔ Included E z a
  rw [decode_encode, ZFSet.mem_powerset, included]

/-- An external predicate can be separated from an individual set
in the domain. We use just the bounded-formula instances. -/
theorem restrict (a : Carrier) (p : Carrier → Prop) :
    ∃ b, ∀ x, E x b ↔ E x a ∧ p x := by
  let q : ZFSet.{0} → Prop := fun z => ∃ x : Carrier, decode x = z ∧ p x
  have hs : ZFSet.sep q (decode a) ⊆ decode a := ZFSet.sep_subset
  have h := (ZFSet.rank_mono hs).trans_lt (ht_lt a)
  refine ⟨encode _ h, ?_⟩
  intro x
  unfold E
  rw [decode_encode, ZFSet.mem_sep]
  constructor
  · rintro ⟨hx, u, hu, hp⟩
    have ux := decode_inj hu
    subst u
    exact ⟨hx, hp⟩
  · rintro ⟨hx, hp⟩
    exact ⟨hx, x, rfl, hp⟩

theorem boundedSeparation : BoundedSeparation E := by
  intro n φ _ a v
  exact restrict a (fun x => φ.eval E Empty.elim (Fin.snoc v x))

theorem minimal (a : Carrier) (h : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y a → ht x ≤ ht y := by
  let s : Set Ordinal.{0} := {i | ∃ x, E x a ∧ ht x = i}
  obtain ⟨u, hu⟩ := h
  have ne : s.Nonempty := ⟨ht u, u, hu, rfl⟩
  obtain ⟨i, hi, least⟩ := wellFounded_lt.has_min s ne
  obtain ⟨x, hx, hxi⟩ := hi
  refine ⟨x, hx, ?_⟩
  intro y hy
  rw [hxi]
  exact le_of_not_gt (least (ht y) ⟨y, hy, rfl⟩)

theorem foundation (a : Carrier) (h : ∃ x, E x a) :
    ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a := by
  obtain ⟨y, hy, least⟩ := minimal a h
  exact ⟨y, hy, fun z hzy hza => (lower hzy).not_ge (least z hza)⟩

/-! The initial segments of the actual von Neumann hierarchy. -/

def level (o : Ordinal.{0}) (ho : o < bound) : Carrier :=
  encode (ZFSet.vonNeumann o) (by rw [ZFSet.rank_vonNeumann]; exact ho)

theorem decode_level (o : Ordinal.{0}) (ho : o < bound) :
    decode (level o ho) = ZFSet.vonNeumann o := by
  unfold level
  rw [decode_encode]

theorem ht_level (o : Ordinal.{0}) (ho : o < bound) :
    ht (level o ho) = o := by
  unfold ht
  rw [decode_level, ZFSet.rank_vonNeumann]

theorem mem_level (x : Carrier) (o : Ordinal.{0}) (ho : o < bound) :
    E x (level o ho) ↔ ht x < o := by
  unfold E ht
  rw [decode_level, ZFSet.mem_vonNeumann]

def IsLevel (x : Carrier) : Prop := decode x = ZFSet.vonNeumann (ht x)

theorem isLevel_level (o : Ordinal.{0}) (ho : o < bound) :
    IsLevel (level o ho) := by
  unfold IsLevel
  rw [ht_level, decode_level]

theorem mem_stage {y : Carrier} (hy : IsLevel y) (x : Carrier) :
    E x y ↔ ht x < ht y := by
  unfold IsLevel at hy
  change decode x ∈ decode y ↔ ZFSet.rank (decode x) < ht y
  rw [hy, ZFSet.mem_vonNeumann]

theorem stage_inclusion {y : Carrier} (hy : IsLevel y) (x : Carrier) :
    Included E x y ↔ ht x ≤ ht y := by
  unfold IsLevel at hy
  rw [included]
  change decode x ⊆ decode y ↔ ZFSet.rank (decode x) ≤ ht y
  rw [hy, ZFSet.subset_vonNeumann]

theorem stage_proper {x y : Carrier} (hx : IsLevel x) (hy : IsLevel y) :
    Proper E x y ↔ ht x < ht y := by
  unfold Proper
  rw [stage_inclusion hy, stage_inclusion hx]
  exact lt_iff_le_not_ge.symm

def zeroLevel : Carrier := level 0 zero_lt_bound

theorem empty (x : Carrier) : ¬ E x zeroLevel := by
  change ¬ E x (level 0 zero_lt_bound)
  rw [mem_level]
  exact not_lt_of_ge (show (0 : Ordinal.{0}) ≤ ht x from bot_le)

theorem infinity :
    ∃ a, (∃ e, (∀ x, ¬ E x e) ∧ E e a) ∧
      ∀ x, E x a → ∃ y, E y a ∧ Successor E x y := by
  refine ⟨level _ omega_lt_bound, ⟨zeroLevel, empty, ?_⟩, ?_⟩
  · rw [mem_level]
    exact (ht_level 0 zero_lt_bound).trans_lt Ordinal.omega0_pos
  · intro x hx
    have hx' := (mem_level x _ omega_lt_bound).mp hx
    have hy : ZFSet.rank (insert (decode x) (decode x)) < Ordinal.omega0 := by
      rw [ZFSet.rank_insert]
      exact max_lt (Ordinal.isSuccLimit_omega0.succ_lt hx') hx'
    let y := encode (insert (decode x) (decode x)) (hy.trans omega_lt_bound)
    have hy' : decode y = insert (decode x) (decode x) :=
      decode_encode _ (hy.trans omega_lt_bound)
    refine ⟨y, ?_, ?_⟩
    · rw [mem_level]
      unfold ht
      rw [hy']
      exact hy
    · intro z
      unfold E
      rw [hy', ZFSet.mem_insert_iff, decode_inj.eq_iff, or_comm]

theorem transitive : TransitiveContainment E := by
  intro x
  have hr := isLevel_level (ht x) (ht_lt x)
  refine ⟨level (ht x) (ht_lt x), (stage_inclusion hr x).mpr ?_, ?_⟩
  · exact (ht_level (ht x) (ht_lt x)).ge
  · intro y hy
    exact (stage_inclusion hr y).mpr (lower hy).le

/-- Cut out just the actual stages through the prescribed ordinal. -/
def segment (a : Ordinal.{0}) (ha : a < bound) : Carrier :=
  let p : ZFSet.{0} → Prop := fun z => z = ZFSet.vonNeumann (ZFSet.rank z)
  encode (ZFSet.sep p (ZFSet.vonNeumann (Order.succ a))) (by
    have hs : ZFSet.sep p (ZFSet.vonNeumann (Order.succ a)) ⊆
        ZFSet.vonNeumann (Order.succ a) := ZFSet.sep_subset
    apply (ZFSet.rank_mono hs).trans_lt
    rw [ZFSet.rank_vonNeumann]
    exact step_lt ha)

theorem mem_segment (a : Ordinal.{0}) (ha : a < bound) (x : Carrier) :
    E x (segment a ha) ↔ ht x ≤ a ∧ IsLevel x := by
  simp only [E, segment, decode_encode, ZFSet.mem_sep, ZFSet.mem_vonNeumann,
    Order.lt_succ_iff, IsLevel, ht]

theorem level_in_segment {a b : Ordinal.{0}} (ha : a < bound)
    (hb : b < bound) (h : b ≤ a) : E (level b hb) (segment a ha) := by
  apply (mem_segment a ha _).mpr
  rw [ht_level]
  exact ⟨h, isLevel_level b hb⟩

theorem starts (a : Ordinal.{0}) (ha : a < bound) :
    StartsAtEmpty E (segment a ha) :=
  ⟨zeroLevel, level_in_segment ha zero_lt_bound (show (0 : Ordinal.{0}) ≤ a from bot_le), empty⟩

theorem linear (a : Ordinal.{0}) (ha : a < bound) :
    LinearStages E (segment a ha) := by
  intro x hx y hy h
  have lx := ((mem_segment a ha x).mp hx).2
  have ly := ((mem_segment a ha y).mp hy).2
  apply (stage_inclusion lx y).mpr
  exact (lt_of_not_ge (fun hxy : ht x ≤ ht y => h ((stage_inclusion ly x).mpr hxy))).le

theorem wellOrdered (a : Ordinal.{0}) (ha : a < bound) :
    WellOrderedStages E (segment a ha) := by
  intro A hA ne
  obtain ⟨x, hx, least⟩ := minimal A ne
  refine ⟨x, hx, ?_⟩
  intro y hy
  have ly := ((mem_segment a ha y).mp (hA y hy)).2
  exact (stage_inclusion ly x).mpr (least y hy)

theorem successors (a : Ordinal.{0}) (ha : a < bound) :
    SuccessorStages E (segment a ha) := by
  intro x hx y hy h
  have lx := ((mem_segment a ha x).mp hx).2
  obtain ⟨hyBound, ly⟩ := (mem_segment a ha y).mp hy
  have xy : ht x < ht y := (stage_proper lx ly).mp h.1
  have sy : Order.succ (ht x) ≤ ht y := Order.succ_le_iff.mpr xy
  have hs := step_lt (ht_lt x)
  have ls := isLevel_level _ hs
  have hsIn := level_in_segment ha hs (sy.trans hyBound)
  have xs : Proper E x (level _ hs) := by
    apply (stage_proper lx ls).mpr
    rw [ht_level]
    exact Order.lt_succ _
  have ys := (stage_inclusion ls y).mp (h.2 _ hsIn xs)
  rw [ht_level] at ys
  have hxy : ht y = Order.succ (ht x) := le_antisymm ys sy
  have p : decode y = ZFSet.powerset (decode x) := by
    calc
      decode y = ZFSet.vonNeumann (ht y) := ly
      _ = ZFSet.vonNeumann (ht x + 1) := congrArg ZFSet.vonNeumann hxy
      _ = ZFSet.powerset (ZFSet.vonNeumann (ht x)) := ZFSet.vonNeumann_add_one _
      _ = ZFSet.powerset (decode x) := congrArg ZFSet.powerset (Eq.symm lx)
  intro z
  change decode z ∈ decode y ↔ Included E z x
  rw [p, ZFSet.mem_powerset, included]

/-- If A has no greatest stage, its union is V_(rank A). Even if A
is empty the same calculation applies, with rank A = 0. -/
theorem limits (a : Ordinal.{0}) (ha : a < bound) :
    LimitStages E (segment a ha) := by
  intro A hA hng
  have info (x : Carrier) (hx : E x A) : ht x ≤ a ∧ IsLevel x :=
    (mem_segment a ha x).mp (hA x hx)
  have bigger (x : Carrier) (hx : E x A) :
      ∃ y, E y A ∧ ht x < ht y := by
    obtain ⟨y, hy, p⟩ := hng x hx
    exact ⟨y, hy, (stage_proper (info x hx).2 (info y hy).2).mp p⟩
  have bA : ht A ≤ a := by
    change ZFSet.rank (decode A) ≤ a
    apply ZFSet.rank_le_iff.mpr
    intro z hz
    obtain ⟨x, e⟩ := lift_member hz
    subst z
    obtain ⟨y, hy, l⟩ := bigger x hz
    exact l.trans_le (info y hy).1
  refine ⟨level (ht A) (ht_lt A), level_in_segment ha (ht_lt A) bA, ?_⟩
  intro u
  rw [mem_level]
  constructor
  · intro h
    change ht u < ZFSet.rank (decode A) at h
    obtain ⟨z, hz, hu⟩ := ZFSet.lt_rank_iff.mp h
    obtain ⟨x, e⟩ := lift_member hz
    subst z
    obtain ⟨y, hy, l⟩ := bigger x hz
    exact ⟨y, hy, (mem_stage (info y hy).2 u).mpr (lt_of_le_of_lt hu l)⟩
  · rintro ⟨y, hy, huy⟩
    exact (lower huy).trans (lower hy)

theorem hierarchy (a : Ordinal.{0}) (ha : a < bound) :
    Subhierarchy E (segment a ha) :=
  ⟨starts a ha, linear a ha, wellOrdered a ha, successors a ha, limits a ha⟩

theorem rank_axiom : RankAxiom E := by
  intro x
  have h := ht_lt x
  refine ⟨level (ht x) h, ⟨segment (ht x) h, hierarchy _ h,
    level_in_segment h h le_rfl⟩, ?_⟩
  apply (stage_inclusion (isLevel_level _ h) x).mpr
  exact (ht_level (ht x) h).ge

theorem properties : BaseProperties E where
  ext := extensionality
  empty := ⟨zeroLevel, empty⟩
  pair := pairs
  union := unions
  power := powers
  infinity := infinity
  foundation := foundation
  transitive := transitive
  separation := boundedSeparation
  rank := rank_axiom

end Cumulative

/-- External well-foundedness is stronger than the internal Foundation axiom. -/
theorem macWellFounded : ∃ (M : Type) (E : M → M → Prop),
    Nonempty M ∧ StrictHomogeneity.MacLane.BaseProperties E ∧ WellFounded E :=
  ⟨Cumulative.Carrier, Cumulative.E, ⟨Cumulative.zeroLevel⟩, Cumulative.properties,
    Cumulative.membership_wf⟩

theorem macModel : ∃ (M : Type) (E : M → M → Prop),
    Nonempty M ∧ StrictHomogeneity.MacLane.BaseProperties E :=
  ⟨Cumulative.Carrier, Cumulative.E, ⟨Cumulative.zeroLevel⟩, Cumulative.properties⟩

end ExactMac

end
