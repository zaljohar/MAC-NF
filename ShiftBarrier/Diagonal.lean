import ExactMac.Theory
import ExactMac.MacModel

/-!
# A model-theoretic obstruction for the Scott shift

The proof is local to one Scott representative. If a bounded relation
described the shift even on this rectangle, composing it with the coded
bijection would enumerate the power set. Pure bounded Separation gives
a contradiction. No instance of Separation with a shift symbol is used.

This argument addresses expansions of a given membership structure.
Non-provability of a comparison of two arithmetic sentences is a separate
question.
-/

namespace ShiftBarrier
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

variable {M : Type} {E : M → M → Prop}

def Preserves (E : M → M → Prop) (j : M ≃ M) : Prop :=
  ∀ x y, E (j x) (j y) ↔ E x y

def HasShift (h : BaseProperties E) : Prop :=
  ∃ j : M ≃ M, Preserves E j ∧ ScottShift h.pair (LowerRank E) j

def LocalGraph (E : M → M → Prop) (j : M ≃ M) (a : M)
    (R : M → M → Prop) : Prop :=
  ∀ x z, E x a → E z (j a) → (R x z ↔ j x = z)

/-- The diagonal uses one bounded existential for the intermediate point
and one for the subset. The code of the second map is a set parameter. -/
theorem no_local_graph (h : BaseProperties E) (j : M ≃ M) (hj : Preserves E j)
    {a p : M} (hp : IsPowerSet E p a) (he : Equinumerous h.pair (j a) p)
    {R : M → M → Prop} (hr : BDefRel E R) (agree : LocalGraph E j a R) : False := by
  obtain ⟨g,hg⟩ := he
  let b := BoundedBoffa.codedToInternal h.pair h.ext hg
  let P (x : M) := ¬ ∃ z, E z (j a) ∧ R x z ∧
    ∃ y, E y p ∧ b.rel z y ∧ E x y
  have hd : BDef E (fun v : Fin 1 → M => P (v 0)) := by
    apply bdef_congr (bdef_not (bdef_ex (.constant (j a))
      (bdef_and (bdef_rel_apply hr (.var 0) (.var 1))
        (bdef_ex (.constant p) (bdef_and
          (bdef_rel_apply b.graph (.var 1) (.var 2)) (bdef_mem (.var 0) (.var 2)))))))
    intro v
    rfl
  letI : Nonempty M := ⟨a⟩
  obtain ⟨φ,dφ,eφ⟩ := hd
  obtain ⟨D,hD⟩ := paramSeparation h.separation φ a dφ
  have cut (x : M) : E x D ↔ E x a ∧ P x :=
    (hD x).trans (and_congr_right fun _ => eφ ![x])
  have dp : E D p := (hp D).mpr (fun x hx => ((cut x).mp hx).1)
  obtain ⟨⟨z,hz⟩,eq⟩ := b.equiv.surjective ⟨D,dp⟩
  obtain ⟨x,rfl⟩ := j.surjective z
  have hx : E x a := (hj x a).mp hz
  have hxg : R x (j x) := (agree x (j x) hx hz).mpr rfl
  have out : ¬ E x D := by
    intro hin
    exact ((cut x).mp hin).2
      ⟨j x,hz,hxg,D,dp,⟨hz,congrArg Subtype.val eq⟩,hin⟩
  apply out
  apply (cut x).mpr
  refine ⟨hx, ?_⟩
  rintro ⟨z,hz',hxz,y,_,⟨hz'',hy⟩,hxy⟩
  have ez := (agree x z hx hz').mp hxz
  subst z
  have same : y = D := hy.symm.trans (congrArg Subtype.val eq)
  exact out (same ▸ hxy)

/-- A single witness a works against every bounded candidate with
arbitrary model parameters. -/
theorem missing_graph (h : BaseProperties E) (j : M ≃ M) (hj : Preserves E j)
    (hs : ScottShift h.pair (LowerRank E) j) :
    ∃ a, ∀ R : M → M → Prop, BDefRel E R → ¬ LocalGraph E j a R := by
  obtain ⟨k,a,p,ha,_,hp,hk⟩ := hs
  have he := ((hk.2 (j a)).mp ((hj a k).mpr ha)).1
  exact ⟨a,fun _ hr => no_local_graph h j hj hp he hr⟩

theorem shift_moves (h : BaseProperties E) (j : M ≃ M) (hj : Preserves E j)
    (hs : ScottShift h.pair (LowerRank E) j) : ∃ x, j x ≠ x := by
  classical
  by_contra no
  have allFixed (x : M) : j x = x := by
    by_contra moved
    exact no ⟨x,moved⟩
  obtain ⟨a,ha⟩ := missing_graph h j hj hs
  apply ha (fun x z => x = z) (bdef_eq (.var 0) (.var 1))
  intro x z _ _
  rw [allFixed x]

/-- Any moved set has a moved member. Surjectivity is needed to handle
points of j(x) that are potentially outside x. -/
theorem moved_member (h : BaseProperties E) (j : M ≃ M) (hj : Preserves E j)
    (x : M) (hx : j x ≠ x) : ∃ y, E y x ∧ j y ≠ y := by
  classical
  by_contra no
  have fix (y : M) (hy : E y x) : j y = y := by
    by_contra ny
    exact no ⟨y,hy,ny⟩
  apply hx
  apply h.ext
  intro z
  constructor
  · intro hz
    obtain ⟨y,rfl⟩ := j.surjective z
    have hy := (hj y x).mp hz
    rwa [fix y hy]
  · intro hz
    have hz' := (hj z x).mpr hz
    rwa [fix z hz] at hz'

theorem no_well_founded_shift (h : BaseProperties E) (wf : WellFounded E) :
    ¬ HasShift h := by
  rintro ⟨j,hj,hs⟩
  obtain ⟨x,hx⟩ := shift_moves h j hj hs
  have fixed : ∀ z, j z = z := by
    intro z
    refine wf.induction (C := fun z => j z = z) z ?_
    intro u ih
    by_contra moved
    obtain ⟨y,hy,ny⟩ := moved_member h j hj u moved
    exact ny (ih y hy)
  exact hx (fixed x)

/-- One and the same Mac model is externally well-founded and has
no expansion by any shift meeting the Scott requirement. -/
theorem mac_without_expansion :
    ∃ (M : Type) (E : M → M → Prop) (_ : Nonempty M) (h : BaseProperties E),
      WellFounded E ∧ ¬ HasShift h := by
  obtain ⟨M,E,ne,h,wf⟩ := ExactMac.macWellFounded
  exact ⟨M,E,ne,h,wf,no_well_founded_shift h wf⟩

/-- The descending chain is external. Its existence does not contradict
the first-order Foundation axiom of the reduct. -/
theorem descending_chain (h : BaseProperties E) (j : M ≃ M) (hj : Preserves E j)
    (hs : ScottShift h.pair (LowerRank E) j) :
    ∃ u : ℕ → M, ∀ n, E (u (n+1)) (u n) ∧ j (u n) ≠ u n := by
  classical
  obtain ⟨x,hx⟩ := shift_moves h j hj hs
  let X := {z : M // j z ≠ z}
  have step (z : X) : ∃ y : X, E y.val z.val := by
    obtain ⟨y,hy,ny⟩ := moved_member h j hj z.val z.property
    exact ⟨⟨y,ny⟩,hy⟩
  choose f hf using step
  let w : ℕ → X := Nat.rec (motive := fun _ => X) ⟨x,hx⟩ (fun _ z => f z)
  exact ⟨fun n => (w n).val,fun n => ⟨hf (w n),(w n).property⟩⟩

end ShiftBarrier
