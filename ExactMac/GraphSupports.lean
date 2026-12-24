import ExactMac.GraphLimit
import ZFF.Reduction

/-!
# Finite supports have the closure properties

Section 5 of the Mac_F manuscript, for any action in which every point has
a finite support. The sorts are the supported subsets of X and the supported
symmetric relations on X and on the supported subsets. With the graph of
ZFF this gives a model of NF directly from finite comparisons: neither
forcing nor a model of ZF is involved. This is a check of the criterion in
GraphLimit. It uses the power sets of Lean, not those of a model of Mac.
-/

namespace ExactMac.GraphLimit
open ZFF.Graph ZFF.EF

variable {G W X C : Type} (P : FreshAction G W X C)

theorem fixes_append {g : G} {D E : List W} (h : ∀ w ∈ D ++ E, P.vertex g w = w) :
    (∀ w ∈ D, P.vertex g w = w) ∧ ∀ w ∈ E, P.vertex g w = w :=
  ⟨fun w m => h w (List.mem_append.mpr (.inl m)), fun w m => h w (List.mem_append.mpr (.inr m))⟩

/-- Membership moves with the action. -/
theorem holds_move (g : G) (Y : P.Supported) (x : X) :
    (P.moveSubset g Y).1 (P.point g x) ↔ Y.1 x := by
  change Y.1 (P.point (P.inv g) (P.point g x)) ↔ _
  rw [P.point_left]

theorem pair_move (g : G) (Y : P.Supported) (x y : X) :
    IsPair (P.moveSubset g Y).1 (P.point g x) (P.point g y) ↔ IsPair Y.1 x y := by
  have inj : ∀ a b, P.point g a = P.point g b ↔ a = b := fun a b =>
    ⟨fun h => by rw [← P.point_left g a, h, P.point_left], congrArg _⟩
  constructor
  · intro h t
    have := h (P.point g t)
    rw [inj, inj] at this
    exact (holds_move P g Y t).symm.trans this
  · intro h t
    have := h (P.point (P.inv g) t)
    rw [← inj _ x, ← inj _ y, P.point_right] at this
    exact this

theorem subset_onto (g : G) (Y : P.Supported) : ∃ Z, P.moveSubset g Z = Y := by
  refine ⟨P.moveSubset (P.inv g) Y, Subtype.ext (funext fun x => propext ?_)⟩
  have := holds_move P g (P.moveSubset (P.inv g) Y) (P.point (P.inv g) x)
  rw [P.point_right] at this
  exact this.trans (holds_move P (P.inv g) Y x)

/-- A symmetric relation supported on the diagonal. -/
def diag {Z : Type} (Y : Z → Prop) (x y : Z) : Prop := x = y ∧ Y x

theorem supported_diag {Z : Type} {act : G → Z → Z} {Y : Z → Prop} {E : List W}
    (inj : ∀ g a b, act g a = act g b → a = b)
    (h : ∀ g, (∀ w ∈ E, P.vertex g w = w) → ∀ x, Y (act g x) ↔ Y x) :
    SupportedGraph P.vertex act (diag Y) :=
  ⟨fun x y => ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩,
    E, fun g hg x y => and_congr ⟨inj g x y, congrArg _⟩ (h g hg x)⟩

def sorted (cover : ∀ x, ∃ L : List W, ∀ g, (∀ w ∈ L, P.vertex g w = w) → P.point g x = x) :
    Sorted where
  X := X
  B Y := ∃ E, P.supports Y E
  R := SupportedGraph P.vertex P.point
  Q := SupportedGraph P.vertex P.moveSubset
  stroke := by
    rintro a ⟨D, hD⟩ b ⟨E, hE⟩
    refine ⟨D ++ E, fun g hg x => ?_⟩
    obtain ⟨h1, h2⟩ := fixes_append P hg
    exact not_congr (and_congr (hD g h1 x) (hE g h2 x))
  single := by
    intro x
    obtain ⟨L, hL⟩ := cover x
    refine ⟨L, fun g hg y => ?_⟩
    change P.point g y = x ↔ y = x
    constructor
    · intro h
      rw [← P.point_left g y, h, ← hL g hg, P.point_left]
      exact (hL g hg).symm ▸ rfl
    · rintro rfl; exact hL g hg
  loops := by
    rintro r ⟨_, E, h⟩
    exact ⟨E, fun g hg x => h g hg x x⟩
  diagonal := by
    rintro b ⟨E, h⟩
    refine ⟨diag b, supported_diag P (fun g x y e => ?_) h, fun x => and_iff_right rfl⟩
    rw [← P.point_left g x, e, P.point_left]
  union := by
    rintro q ⟨_, E, h⟩
    refine ⟨E, fun g hg x => ?_⟩
    constructor
    · rintro ⟨c, h1, h2⟩
      obtain ⟨d, rfl⟩ := subset_onto P g c
      exact ⟨d, (h g hg d d).mp h1, (holds_move P g d x).mp h2⟩
    · rintro ⟨c, h1, h2⟩
      exact ⟨P.moveSubset g c, (h g hg c c).mpr h1, (holds_move P g c x).mpr h2⟩
  comp := by
    rintro q ⟨_, D, hD⟩ q' ⟨_, E, hE⟩
    let Y : P.Supported → Prop := fun c => ∃ x y z, ∃ d e : P.Supported,
      IsPair d.1 x y ∧ IsPair e.1 y z ∧ IsPair c.1 x z ∧ q d d ∧ q' e e
    refine ⟨diag Y, supported_diag P (E := D ++ E) ?_ ?_, fun c => and_iff_right rfl⟩
    · intro g a b e
      refine Subtype.ext (funext fun x => propext ?_)
      rw [← holds_move P g a, ← holds_move P g b, e]
    · intro g hg c
      obtain ⟨h1, h2⟩ := fixes_append P hg
      constructor
      · rintro ⟨x, y, z, d, e, p1, p2, p3, t1, t2⟩
        obtain ⟨d, rfl⟩ := subset_onto P g d
        obtain ⟨e, rfl⟩ := subset_onto P g e
        rw [← P.point_right g x, ← P.point_right g y, ← P.point_right g z] at *
        exact ⟨_, _, _, d, e, (pair_move P g _ _ _).mp p1, (pair_move P g _ _ _).mp p2,
          (pair_move P g _ _ _).mp p3, (hD g h1 _ _).mp t1, (hE g h2 _ _).mp t2⟩
      · rintro ⟨x, y, z, d, e, p1, p2, p3, t1, t2⟩
        exact ⟨_, _, _, P.moveSubset g d, P.moveSubset g e, (pair_move P g _ _ _).mpr p1,
          (pair_move P g _ _ _).mpr p2, (pair_move P g _ _ _).mpr p3,
          (hD g h1 _ _).mpr t1, (hE g h2 _ _).mpr t2⟩
  overlap := by
    refine ⟨fun b c => ∃ x, b.1 x ∧ c.1 x, ⟨fun b c => ?_, [], fun g _ b c => ?_⟩,
      fun _ _ => Iff.rfl⟩
    · exact exists_congr fun x => and_comm
    · constructor
      · rintro ⟨x, h1, h2⟩; exact ⟨P.point (P.inv g) x, h1, h2⟩
      · rintro ⟨x, h1, h2⟩
        exact ⟨P.point g x, (holds_move P g b x).mpr h1, (holds_move P g c x).mpr h2⟩
  hat := by
    rintro r ⟨_, E, h⟩
    let Y : P.Supported → Prop := fun b => ∃ x y, IsPair b.1 x y ∧ r x y
    refine ⟨diag Y, supported_diag P (E := E) ?_ ?_, fun c => and_iff_right rfl⟩
    · intro g a b e
      refine Subtype.ext (funext fun x => propext ?_)
      rw [← holds_move P g a, ← holds_move P g b, e]
    · intro g hg c
      constructor
      · rintro ⟨x, y, p, t⟩
        rw [← P.point_right g x, ← P.point_right g y] at *
        exact ⟨_, _, (pair_move P g _ _ _).mp p, (h g hg _ _).mp t⟩
      · rintro ⟨x, y, p, t⟩
        exact ⟨_, _, (pair_move P g _ _ _).mpr p, (h g hg _ _).mpr t⟩

/-- The criterion applied to the graph of ZFF. -/
theorem nf_from_graph : BoffaF.HasNF := by
  refine nf_of_comparisons fun n => ?_
  obtain ⟨a, b, c, d, _, _, _, e⟩ := ZFF.graph_agreement n
  let h := ZFF.Ray.highCut b c d
  refine ⟨sorted (ZFF.Ray.action a h) fun x => ?_, e⟩
  obtain ⟨L, hL, _⟩ := ZFF.Ray.cover a h x
  exact ⟨L, hL⟩

end ExactMac.GraphLimit
