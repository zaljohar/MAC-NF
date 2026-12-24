import ZFF.BitSystem
import ZFF.Symmetry
import ZFF.Congruence

namespace ZFF.Force

private theorem combineTruth {P : Type} [Site P] (θ : Iso P) (u v : Truth P)
    (q r : P) (rq : r ≤ q) (rs : r ≤ θ.f q)
    (hu : u q ∨ u.neg q) (hv : v q ∨ v.neg q)
    (eq : ∀ p, v (θ.f p) ↔ u p) : v q ↔ u q := by
  constructor
  · intro h
    have e := v.mono rq h
    have k : u (θ.g r) := (eq _).mp (by rw [θ.right]; exact e)
    have t : θ.g r ≤ q := (θ.ord _ _).mp (by rw [θ.right]; exact rs)
    exact hu.resolve_right (fun hn => hn _ t k)
  · intro h
    have k := v.mono rs ((eq _).mpr h)
    exact hv.resolve_right (fun hn => hn _ rq k)

theorem traceSupport (a : Nat) (h : Nat → Nat) (L : Type)
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat) (q : Condition (Ray.X a h) L)
    {Y : Type} (act : Ray.G → Y → Y) (φ : Y → Truth (Condition (Ray.X a h) L))
    (dec : ∀ y, φ y q ∨ (φ y).neg q)
    (eq : (bits a h L).often (fun g => ∀ p y,
      φ (act g.base y) (((bits a h L).shift g).f p) ↔ φ y p)) :
    ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) →
      ∀ y, φ (act g y) q ↔ φ y q := by
  obtain ⟨E,hE⟩ := displaceSupport a h L pair inj nat ni q _ eq
  refine ⟨E, ?_⟩
  intro g hg y
  obtain ⟨j, rfl, hj, r, rq, rs⟩ := hE g hg
  exact combineTruth ((bits a h L).shift j) _ _ q r rq rs (dec y) (dec _) (fun p => hj p y)

end ZFF.Force

namespace ZFF.Force

/-- Every membership trace in a decisive carrier has a graph support when
the test points are represented by names moving equivariantly. The ambient
name z may be arbitrary in the carrier. -/
theorem memTrace {a : Nat} {h : Nat → Nat} {L X : Type}
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    {q : Condition (Ray.X a h) L} {C : (bits a h L).HS → Prop}
    (hq : (bits a h L).bv.Good q C) (act : Ray.G → X → X)
    (k : X → (bits a h L).HS) (hk : ∀ x, C (k x))
    (he : ∀ (j : Lift a h L) x p, (bits a h L).bv.eqv ((bits a h L).move j (k x))
      (k (act j.base x)) p)
    (z : Subtype C) : ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) →
      ∀ x, (bits a h L).bv.mem (k (act g x)) z.val q ↔ (bits a h L).bv.mem (k x) z.val q := by
  let S := bits a h L
  apply traceSupport a h L pair inj nat ni q act (fun x => S.bv.mem (k x) z.val)
    (fun x => hq.decide_mem ⟨k x,hk x⟩ z)
  apply S.upward (S.support z.val)
  intro j hz p x
  have same := S.bv.mem_same (he j x ((S.shift j).f p)) (hz ((S.shift j).f p))
  exact same.at_self.symm.trans (S.mem_move j (k x) z.val p)

end ZFF.Force
