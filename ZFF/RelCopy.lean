import ZFF.Family
import ZFF.Pairs
import ZFF.SupportedFrames
import ZFF.BitSystem

/-!
A supported symmetric relation gives a hereditarily symmetric name for
its family of unordered pairs. Separation of point names at every condition
ensures that membership of an unordered pair reads back the exact relation,
including its diagonal.
-/

namespace ZFF.Force

variable {a : Nat} {h : Nat → Nat} {L X : Type}

theorem relCopy (act : Ray.G → X → X) (onto : ∀ g, Function.Surjective (act g))
    (f : X → (bits a h L).HS)
    (hi : ∀ x y p, (bits a h L).bv.eqv (f x) (f y) p → x = y)
    (he : ∀ (j : Lift a h L) x p,
      (bits a h L).bv.eqv ((bits a h L).move j (f x)) (f (act j.base x)) p) :
    ∃ k : (Graph.supportedFrame (fun (g : Ray.G) => g.toFun) act).Graph → (bits a h L).HS,
      ∀ R x y p,
        (bits a h L).bv.mem ((bits a h L).unordered (f x) (f y)) (k R) p ↔ R.val x y := by
  let S := bits a h L
  apply Classical.axiomOfChoice (α := (Graph.supportedFrame (fun (g : Ray.G) => g.toFun) act).Graph)
    (β := fun _ => S.HS) (r := fun R t => ∀ x y p,
      S.bv.mem (S.unordered (f x) (f y)) t p ↔ R.val x y)
  intro R
  obtain ⟨sym, E, fixR⟩ := R.property
  let D := {u : X × X // R.val u.1 u.2}
  let pair := fun d : D => S.unordered (f d.val.1) (f d.val.2)
  have inv : S.often (fun j =>
      (∀ i, ∃ l, ∀ p, S.bv.eqv (S.move j (pair i)) (pair l) p) ∧
      (∀ l, ∃ i, ∀ p, S.bv.eqv (S.move j (pair i)) (pair l) p)) := by
    apply S.upward (basicOften a h L E)
    intro j hj
    have shift (x y : X) (p) : S.bv.eqv (S.move j (S.unordered (f x) (f y)))
        (S.unordered (f (act j.base x)) (f (act j.base y))) p := by
      rw [S.unordered_move]
      exact S.unordered_congr (he j x) (he j y) p
    constructor
    · rintro ⟨⟨x,y⟩,e⟩
      exact ⟨⟨(act j.base x, act j.base y), (fixR j.base hj x y).mpr e⟩, shift x y⟩
    · rintro ⟨⟨u,v⟩,e⟩
      obtain ⟨x,rfl⟩ := onto j.base u
      obtain ⟨y,rfl⟩ := onto j.base v
      exact ⟨⟨(x,y), (fixR j.base hj x y).mp e⟩, shift x y⟩
  obtain ⟨t, ht⟩ := S.family pair inv
  refine ⟨t, fun x y p => ?_⟩
  rw [ht]
  constructor
  · intro hmem
    obtain ⟨q,_,⟨⟨u,v⟩,e⟩,eq⟩ := hmem p (Site.refl p)
    rcases (S.unordered_eq f hi x y u v q).mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact (sym y x).mp e
  · exact fun e q _ => ⟨q, Site.refl q, ⟨(x,y),e⟩, S.bv.refl _ _⟩

end ZFF.Force
