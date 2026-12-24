import ZFF.Trace
import ZFF.DecisiveZF
import ZFF.Pairs
import ZFF.SupportedFrames

/-!
Recover both directions of the incidence comparison. A decisive quotient
that contains the specified names for pairs and graphs has exactly the
supported graph traces on the indicated set of points.
-/

namespace ZFF.Force
open EF

abbrev view {X : Type} (act : Ray.G → X → X) :=
  Graph.supportedFrame (fun (g : Ray.G) => g.toFun) act

variable {a : Nat} {h : Nat → Nat} {L X : Type}
  {q : Condition (Ray.X a h) L} {C : (bits a h L).HS → Prop}

theorem frameRealization
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (hq : (bits a h L).bv.Good q C)
    (zf : ZF ((bits a h L).bv.base q C))
    (act : Ray.G → X → X) (f : X → (bits a h L).HS)
    (hi : ∀ x y p, (bits a h L).bv.eqv (f x) (f y) p → x = y)
    (he : ∀ (j : Lift a h L) x p, (bits a h L).bv.eqv ((bits a h L).move j (f x))
      (f (act j.base x)) p)
    (k : (view act).Graph → (bits a h L).HS)
    (rel : ∀ R x y p, (bits a h L).bv.mem ((bits a h L).unordered (f x) (f y))
      (k R) p ↔ R.val x y)
    (hf : ∀ x, C (f x))
    (hp : ∀ x y, C ((bits a h L).unordered (f x) (f y)))
    (hk : ∀ R, C (k R))
    (T : (bits a h L).bv.Model q C)
    (exactT : ∀ z, ((bits a h L).bv.base q C).mem z T ↔
      ∃ x, z = (bits a h L).bv.mk q C ⟨f x, hf x⟩) :
    Nonempty (Transport (view act) (arena ((bits a h L).bv.base q C) T)) := by
  let S := bits a h L
  let B := S.bv.base q C
  let e := fun x => S.bv.mk q C ⟨f x, hf x⟩
  let e' : X → {x // B.mem x T} := fun x => ⟨e x, (exactT _).mpr ⟨x,rfl⟩⟩
  let u (x y : X) : Subtype C := ⟨S.unordered (f x) (f y), hp x y⟩
  have edge (r : Subtype C) (x y : X) :
      Edge B (S.bv.mk q C r) (e x) (e y) ↔ S.bv.mem (u x y).val r.val q := by
    have hu : Pair B (e x) (e y) (S.bv.mk q C (u x y)) :=
      (hq.pair_mk ⟨f x,hf x⟩ ⟨f y,hf y⟩ (u x y)).mpr (S.unordered_spec _ _ _)
    constructor
    · rintro ⟨p,hm,heq⟩
      rw [pair_ext zf heq hu] at hm
      exact hm
    · exact fun hm => ⟨S.bv.mk q C (u x y),hm,hu⟩
  refine ⟨⟨e', ?_, ?_, ?_, ?_⟩⟩
  · intro x y heq
    exact hi x y q ((S.bv.eq_mk q C ⟨f x,hf x⟩ ⟨f y,hf y⟩).mp (congrArg Subtype.val heq))
  · intro z
    obtain ⟨x,hx⟩ := (exactT z.val).mp z.property
    exact ⟨x,Subtype.ext hx.symm⟩
  · intro R
    let r : Subtype C := ⟨k R,hk R⟩
    exact ⟨S.bv.mk q C r, fun x y => (rel R x y q).symm.trans (edge r x y).symm⟩
  · intro z
    obtain ⟨r,rfl⟩ := S.bv.mk_surj q C z
    let R := fun x y => Edge B (S.bv.mk q C r) (e x) (e y)
    have flip (x y : X) (t : R x y) : R y x := by
      obtain ⟨p,hm,hu⟩ := t
      exact ⟨p,hm,fun w => (hu w).trans or_comm⟩
    let prod := fun (g : Ray.G) (v : X × X) => (act g v.1, act g v.2)
    let tests := fun v : X × X => (u v.1 v.2).val
    have moves (j : Lift a h L) (v : X × X) (p) :
        S.bv.eqv (S.move j (tests v)) (tests (prod j.base v)) p := by
      change S.bv.eqv (S.move j (S.unordered (f v.1) (f v.2)))
        (S.unordered (f (act j.base v.1)) (f (act j.base v.2))) p
      rw [S.unordered_move j (f v.1) (f v.2)]
      exact S.unordered_congr (he j v.1) (he j v.2) p
    obtain ⟨E,fixed⟩ := memTrace pair inj nat ni hq prod tests (fun v => hp v.1 v.2) moves r
    have valid : Graph.SupportedGraph (fun (g : Ray.G) => g.toFun) act R := by
      refine ⟨fun x y => ⟨flip x y,flip y x⟩, E, ?_⟩
      intro g hg x y
      exact (edge r _ _).trans ((fixed g hg (x,y)).trans (edge r x y).symm)
    exact ⟨⟨R,valid⟩,fun _ _ => Iff.rfl⟩

end ZFF.Force
