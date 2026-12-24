import ZFF.Copy
import ZFF.Family

/-!
A supported subset determines a pure name. Membership at a point of
the original family is absolute at every condition. An arbitrary name
belongs exactly when it is densely equal to one of the listed names.
-/
namespace ZFF.Force

private theorem move_by_members {P : Type} [Site P] (S : System P) (j : S.G)
    (u v : S.HS)
    (h : ∀ z p, S.bv.mem (S.move j z) v ((S.shift j).f p) ↔ S.bv.mem z u p) :
    ∀ p, S.bv.eqv (S.move j u) v p := by
  have same (z : S.HS) (q : P) : S.bv.mem z (S.move j u) q ↔ S.bv.mem z v q := by
    obtain ⟨x,rfl⟩ := S.move_onto j z
    let s := S.shift j
    have t := (S.mem_move j x u (s.g q)).trans (h x (s.g q)).symm
    rw [s.right] at t
    exact t
  intro p
  apply Name.eqv_iff.mpr
  exact ⟨fun i q _ hq => (same (S.kid (S.move j u) i) q).mp
      (Name.kid_mem _ i hq),
    fun i q _ hq => (same (S.kid v i) q).mpr (Name.kid_mem _ i hq)⟩

variable {a : Nat} {h : Nat → Nat} {L : Type}

theorem upperCopy (f : Ray.X a h → (bits a h L).HS)
    (hi : ∀ x y p, (bits a h L).bv.eqv (f x) (f y) p → x = y)
    (he : ∀ (j : Lift a h L) x p, (bits a h L).bv.eqv ((bits a h L).move j (f x))
      (f ((Ray.action a h).point j.base x)) p) :
    ∃ k : (Ray.action a h).Supported → (bits a h L).HS,
      (∀ x y p, (bits a h L).bv.eqv (k x) (k y) p → x = y) ∧
      (∀ (j : Lift a h L) x p, (bits a h L).bv.eqv ((bits a h L).move j (k x))
        (k ((Ray.action a h).moveSubset j.base x)) p) ∧
      ∀ R z p, (bits a h L).bv.mem z (k R) p ↔
        Dense p (fun r => ∃ x, R.val x ∧ (bits a h L).bv.eqv z (f x) r) := by
  let A := Ray.action a h
  let S := bits a h L
  have make (R : A.Supported) : ∃ u : S.HS, ∀ z p, S.bv.mem z u p ↔
      Dense p (fun r => ∃ x, R.val x ∧ S.bv.eqv z (f x) r) := by
    obtain ⟨E, hE⟩ := R.property
    let b := fun x : Subtype R.val => f x.val
    have invariant : S.often (fun j =>
      (∀ i, ∃ l, ∀ p, S.bv.eqv (S.move j (b i)) (b l) p) ∧
      (∀ l, ∃ i, ∀ p, S.bv.eqv (S.move j (b i)) (b l) p)) := by
      apply S.upward (basicOften a h L E)
      intro j hj
      let g := Lift.base j
      have fix := hE g hj
      constructor
      · rintro ⟨x,hx⟩
        exact ⟨⟨A.point g x, (fix x).mpr hx⟩, he j x⟩
      · rintro ⟨x,hx⟩
        have e := A.point_right g x
        have hx' := (fix (A.point (A.inv g) x)).mp (e.symm ▸ hx)
        refine ⟨⟨_,hx'⟩, fun p => ?_⟩
        have t := he j (A.point (A.inv g) x) p
        rw [e] at t
        exact t
    obtain ⟨u,hu⟩ := S.family b invariant
    refine ⟨u, fun z p => (hu z p).trans ?_⟩
    constructor
    · intro d q hq
      obtain ⟨r,hr,⟨x,hx⟩,e⟩ := d q hq
      exact ⟨r,hr,x,hx,e⟩
    · intro d q hq
      obtain ⟨r,hr,x,hx,e⟩ := d q hq
      exact ⟨r,hr,⟨x,hx⟩,e⟩
  obtain ⟨k,hk⟩ := Classical.axiomOfChoice make
  have read (x : Ray.X a h) (R : A.Supported) (p) : S.bv.mem (f x) (k R) p ↔ R.val x := by
    rw [hk]
    constructor
    · intro d
      obtain ⟨r,_,y,hy,e⟩ := d p (Site.refl p)
      exact (hi x y r e).symm ▸ hy
    · exact fun hx q _ => ⟨q,Site.refl q,x,hx,S.bv.refl _ _⟩
  refine ⟨k, ?_, ?_, hk⟩
  · intro R T p e
    apply Subtype.ext
    funext x
    apply propext
    exact (read x R p).symm.trans
      ((Name.mem_congr (Name.refl (f x).val p) e).trans (read x T p))
  · intro j R
    let g := j.base
    apply move_by_members S j
    intro z p
    rw [hk, hk]
    apply (S.shift j).dense_pres
    intro r
    constructor
    · rintro ⟨x,hx,e⟩
      let y := A.point (A.inv g) x
      have t := he j y ((S.shift j).f r)
      have u : A.point g y = x := A.point_right g x
      rw [u] at t
      exact ⟨y,hx,(S.eqv_move j z (f y) r).mp
        (S.bv.trans _ _ _ _ e (S.bv.symm _ _ _ t))⟩
    · rintro ⟨x,hx,e⟩
      refine ⟨A.point g x, ?_, S.bv.trans _ _ _ _
        ((S.eqv_move j z (f x) r).mpr e) (he j x _)⟩
      change R.val (A.point (A.inv g) (A.point g x))
      rwa [A.point_left]

end ZFF.Force
