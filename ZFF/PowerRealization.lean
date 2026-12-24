import ZFF.FrameRealization
import ZFF.Upper

/-!
The full internal power set, computed by ZF in the decisive quotient,
has exactly the supported subsets of the point carrier as elements.
The argument makes no assumption about the graph of the eventual bijection.
-/
namespace ZFF.Force
variable {a : Nat} {h : Nat → Nat} {L : Type}
  {q : Condition (Ray.X a h) L} {C : (bits a h L).HS → Prop}

def fullRegion (a : Nat) (h : Nat → Nat) : (Ray.action a h).Supported :=
  ⟨fun _ => True, [], fun _ _ _ => Iff.rfl⟩

theorem powerRealization
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (hq : (bits a h L).bv.Good q C)
    (zf : ZF ((bits a h L).bv.base q C))
    (f : Ray.X a h → (bits a h L).HS)
    (hi : ∀ x y p, (bits a h L).bv.eqv (f x) (f y) p → x = y)
    (he : ∀ (j : Lift a h L) x p, (bits a h L).bv.eqv ((bits a h L).move j (f x))
      (f ((Ray.action a h).point j.base x)) p)
    (k : (Ray.action a h).Supported → (bits a h L).HS)
    (read : ∀ R z p, (bits a h L).bv.mem z (k R) p ↔
        Dense p (fun r => ∃ x, R.val x ∧ (bits a h L).bv.eqv z (f x) r))
    (hf : ∀ x, C (f x)) (hk : ∀ R, C (k R))
    (listed : ∀ z, C z → (bits a h L).bv.mem z (k (fullRegion a h)) q →
       ∃ x, (bits a h L).bv.eqv z (f x) q) :
    ∃ T P : (bits a h L).bv.Model q C,
      (∀ z, ((bits a h L).bv.base q C).mem z P ↔ Sub ((bits a h L).bv.base q C) z T) ∧
      (∀ z, ((bits a h L).bv.base q C).mem z T ↔
         ∃ x, z = (bits a h L).bv.mk q C ⟨f x, hf x⟩) ∧
      (∀ z, ((bits a h L).bv.base q C).mem z P ↔
         ∃ R, z = (bits a h L).bv.mk q C ⟨k R, hk R⟩) := by
  let S := bits a h L
  let B := S.bv.base q C
  let A := Ray.action a h
  let e := fun x => S.bv.mk q C ⟨f x,hf x⟩
  let b := fun R => S.bv.mk q C ⟨k R,hk R⟩
  let T := b (fullRegion a h)
  have test (x : Ray.X a h) (R : A.Supported) : B.mem (e x) (b R) ↔ R.val x := by
    apply (read R (f x) q).trans
    constructor
    · intro d
      obtain ⟨r,_,y,hy,eq⟩ := d q (Site.refl q)
      exact (hi x y r eq).symm ▸ hy
    · exact fun hx r _ => ⟨r,Site.refl r,x,hx,S.bv.refl _ _⟩
  have contains (x : Ray.X a h) : B.mem (e x) T := (test x (fullRegion a h)).mpr trivial
  have pts (z) : B.mem z T ↔ ∃ x, z = e x := by
    constructor
    · obtain ⟨w,rfl⟩ := S.bv.mk_surj q C z
      intro hz
      obtain ⟨x,hx⟩ := listed w.val w.property hz
      exact ⟨x,(S.bv.eq_mk q C w ⟨f x,hf x⟩).mpr hx⟩
    · rintro ⟨x,rfl⟩
      exact contains x
  have sub (R : A.Supported) : Sub B (b R) T := by
    intro z
    obtain ⟨w,rfl⟩ := S.bv.mk_surj q C z
    intro hw
    apply (read (fullRegion a h) w.val q).mpr
    intro r hr
    obtain ⟨s,hs,x,_,eq⟩ := (read R w.val q).mp hw r hr
    exact ⟨s,hs,x,trivial,eq⟩
  obtain ⟨P,pow⟩ := zf.power T
  refine ⟨T,P,pow,pts,fun z => (pow z).trans ?_⟩
  constructor
  · obtain ⟨w,rfl⟩ := S.bv.mk_surj q C z
    intro hz
    obtain ⟨E,hE⟩ := memTrace pair inj nat ni hq A.point f hf he w
    let R : A.Supported := ⟨fun x => B.mem (e x) (S.bv.mk q C w), E,hE⟩
    refine ⟨R,zf.ext _ _ ?_⟩
    intro t
    by_cases ht : B.mem t T
    · obtain ⟨x,rfl⟩ := (pts t).mp ht
      exact (test x R).symm
    · exact ⟨fun hm => False.elim (ht (hz t hm)), fun hm => False.elim (ht (sub R t hm))⟩
  · rintro ⟨R,rfl⟩
    exact sub R

end ZFF.Force
