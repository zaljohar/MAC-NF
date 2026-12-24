import ZFF.Capacity
import ZFF.PowerRealization
import ZFF.RelCopy
import ZFF.Selection
import ZFF.SymZF
import ZFF.Reduction

/-!
One decisive condition serves both incidence frames. The list of kinds of
seed names makes explicit which objects must be present before closing
under first-order witnesses. No external comparison map is used here.
-/
namespace ZFF.Force

inductive Seed (a : Nat) (h : Nat → Nat) where
  | point (x : Ray.X a h)
  | upper (R : (Ray.action a h).Supported)
  | pair (x y : Ray.X a h)
  | upperPair (R T : (Ray.action a h).Supported)
  | rel (D : (Ray.frame a h).Graph)
  | upperRel (D : (Ray.nextFrame a h).Graph)

/-- Both complete frames are realized simultaneously, at all finite
depths, for each fixed choice of a graph region and an alphabet. -/
theorem realizeFrames (a : Nat) (h : Nat → Nat) :
    ∃ (M : Type 1) (B : Base M) (T P : M), ZF B ∧
    (∀ z, B.mem z P ↔ Sub B z T) ∧
    Nonempty (EF.Transport (Ray.frame a h) (EF.arena B T)) ∧
    Nonempty (EF.Transport (Ray.nextFrame a h) (EF.arena B P)) := by
  let A := Ray.action a h
  let L := Supply (Seed a h)
  let S := bits a h L
  obtain ⟨f,hi,he⟩ := copiedPoints a h L Supply.join Supply.join_inj Supply.number Supply.number_inj
  obtain ⟨k,ki,ke,read⟩ := upperCopy f hi he
  have onto (g : Ray.G) : Function.Surjective (A.point g) :=
    fun x => ⟨A.point (A.inv g) x,A.point_right g x⟩
  have upperOnto (g : Ray.G) : Function.Surjective (A.moveSubset g) := by
    intro R
    refine ⟨A.moveSubset (A.inv g) R, Subtype.ext ?_⟩
    funext x
    change R.val (A.point (A.inv (A.inv g)) (A.point (A.inv g) x)) = R.val x
    rw [A.point_left]
  obtain ⟨d,hd⟩ := relCopy A.point onto f hi he
  obtain ⟨t,ht⟩ := relCopy A.moveSubset upperOnto k ki ke
  let seed : Seed a h → S.HS
    | .point x => f x
    | .upper R => k R
    | .pair x y => S.unordered (f x) (f y)
    | .upperPair x y => S.unordered (k x) (k y)
    | .rel r => d r
    | .upperRel r => t r
  let u := k (fullRegion a h)
  have hu (z : S.HS) (p) : S.bv.mem z u p ↔ Dense p (fun r => ∃ x, S.bv.eqv z (f x) r) := by
    apply (read (fullRegion a h) z p).trans
    constructor
    · intro m q hq
      obtain ⟨r,hr,x,_,eq⟩ := m q hq
      exact ⟨r,hr,x,eq⟩
    · intro m q hq
      obtain ⟨r,hr,x,eq⟩ := m q hq
      exact ⟨r,hr,x,trivial,eq⟩
  obtain ⟨q,C,inc,g,listed⟩ := S.bv.select (bitsClosed Supply.join Supply.join_inj)
    Supply.join Supply.join_inj Supply.number Supply.number_inj
    Supply.item Supply.item_inj seed f u hu
  have zf := g.zf S.zf
  have hf : ∀ x, C (f x) := fun x => inc (.point x)
  have hk : ∀ R, C (k R) := fun R => inc (.upper R)
  obtain ⟨T,P,pow,pts,upper⟩ := powerRealization Supply.join Supply.join_inj Supply.number
    Supply.number_inj g zf f hi he k read hf hk listed
  refine ⟨S.bv.Model q C,S.bv.base q C,T,P,zf,pow,?_,?_⟩
  · exact frameRealization Supply.join Supply.join_inj Supply.number Supply.number_inj
      g zf A.point f hi he d hd hf (fun x y => inc (.pair x y)) (fun r => inc (.rel r)) T pts
  · exact frameRealization Supply.join Supply.join_inj Supply.number Supply.number_inj
      g zf A.moveSubset k ki ke t ht hk (fun x y => inc (.upperPair x y))
      (fun r => inc (.upperRel r)) P upper

end ZFF.Force

namespace ZFF

theorem pure_transfer : PureTransfer.{1} := by
  intro a b c d _ _ _ n
  obtain ⟨M,B,T,P,zf,pow,⟨left⟩,⟨right⟩⟩ :=
    Force.realizeFrames a (Ray.highCut b c d)
  exact ⟨M,B,T,P,zf,pow,left.colorEq n,right.colorEq n⟩

end ZFF
