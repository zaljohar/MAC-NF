import ExactMac.GraphRead

/-! The bijection read off from a map of points onto subsets, with its description.
This is `solution_of_map` from `ExactMac/GraphRead.lean` with a stronger conclusion. -/

namespace ExactMac.GraphLimit
open FirstOrder Language ZFF.EF
variable {U : Type}

theorem solution_on {H : Rels U} (hc : H.Core) {m : U → U → Prop}
    (so : ∀ x y, m x y → (H.S 0 x ∧ H.S 1 y) ∨ (H.S 2 x ∧ H.S 3 y))
    (eqv : ∀ x y x' y', m x y → m x' y' → H.S 0 x → H.S 0 x' → (x = x' ↔ y = y'))
    (te : ∀ r q x y x' y', m r q → m x y → m x' y' → H.S 2 r → H.S 0 x → H.S 0 x' →
        (H.T r x x' ↔ H.T q y y'))
    (fo : ∀ x, (H.S 0 x ∨ H.S 2 x) → ∃ y, m x y)
    (ba : ∀ y, (H.S 1 y ∨ H.S 3 y) → ∃ x, m x y) :
    ∃ S : Solution {x // H.S 0 x}, ∀ y x, S.f y x ↔ ∃ c, H.S 1 c ∧ m y.1 c ∧ H.T c x.1 x.1 := by
  classical
  have dis := fun x => (hc.apart x).1
  have dis' := fun x => (hc.apart x).2
  let X := {x // H.S 0 x}
  have g1 : ∀ x : X, ∃ y, m x.1 y ∧ H.S 1 y := by
    rintro ⟨x, hx⟩
    obtain ⟨y, h⟩ := fo x (Or.inl hx)
    rcases so x y h with k | k
    · exact ⟨y, h, k.2⟩
    · exact absurd ⟨hx, k.1⟩ (dis x)
  choose F hF hF1 using g1
  have onto : ∀ b, H.S 1 b → ∃ x : X, F x = b := by
    intro b hb
    obtain ⟨x, h⟩ := ba b (Or.inl hb)
    rcases so x b h with k | k
    · exact ⟨⟨x, k.1⟩, (eqv _ _ _ _ (hF ⟨x, k.1⟩) h k.1 k.1).mp rfl⟩
    · exact absurd ⟨hb, k.2⟩ (dis' b)
  have push : ∀ r, H.S 2 r → ∃ q, H.S 3 q ∧ ∀ x y : X, H.T r x.1 y.1 ↔ H.T q (F x) (F y) := by
    intro r hr
    obtain ⟨q, h⟩ := fo r (Or.inr hr)
    rcases so r q h with k | k
    · exact absurd ⟨k.1, hr⟩ (dis r)
    · exact ⟨q, k.2, fun x y => te _ _ _ _ _ _ h (hF x) (hF y) hr x.2 y.2⟩
  have pull : ∀ q, H.S 3 q → ∃ r, H.S 2 r ∧ ∀ x y : X, H.T r x.1 y.1 ↔ H.T q (F x) (F y) := by
    intro q hq
    obtain ⟨r, h⟩ := ba q (Or.inr hq)
    rcases so r q h with k | k
    · exact absurd ⟨k.2, hq⟩ (dis' q)
    · exact ⟨r, k.1, fun x y => te _ _ _ _ _ _ h (hF x) (hF y) k.1 x.2 y.2⟩
  let f : X → X → Prop := fun y x => H.T (F y) x.1 x.1
  let B : (X → Prop) → Prop := fun b => ∃ c, H.S 1 c ∧ ∀ x : X, b x ↔ H.T c x.1 x.1
  have name : ∀ b, B b → ∃ y : X, ∀ x : X, b x ↔ f y x := by
    rintro b ⟨c, hc, h⟩; obtain ⟨y, rfl⟩ := onto c hc; exact ⟨y, h⟩
  -- images and inverse images of sets
  have image : ∀ b, B b → ∃ q, H.S 3 q ∧ ∀ x : X, H.T q (F x) (F x) ↔ b x := by
    rintro b ⟨c, hc1, hb⟩
    obtain ⟨r, hr, h⟩ := hc.diagonal c hc1
    obtain ⟨q, hq, k⟩ := push r hr
    exact ⟨q, hq, fun x => (k x x).symm.trans ((h x.1 x.2).trans (hb x).symm)⟩
  have inverse : ∀ q, H.S 3 q → B fun x : X => H.T q (F x) (F x) := by
    intro q hq
    obtain ⟨r, hr, k⟩ := pull q hq
    obtain ⟨b, hb, h⟩ := hc.loops r hr
    exact ⟨b, hb, fun x => (k x x).symm.trans (h x.1 x.2).symm⟩
  have pairs : ∀ a x y : X, H.Pr (F a) x.1 y.1 ↔ IsPair (f a) x y := by
    intro a x y
    constructor
    · intro h z; rw [Subtype.ext_iff, Subtype.ext_iff]; exact h z.1 z.2
    · intro h t ht
      have := h ⟨t, ht⟩
      rw [Subtype.ext_iff, Subtype.ext_iff] at this; exact this
  have same : ∀ {a b : X → Prop}, B a → (∀ x, b x ↔ a x) → B b := fun ⟨c, h, k⟩ e =>
    ⟨c, h, fun x => (e x).trans (k x)⟩
  refine ⟨{
    B := B, f := f, into := fun x => ⟨F x, hF1 x, fun _ => Iff.rfl⟩, inj := ?_, onto := ?_
    stroke := ?_, single := ?_, union := ?_, comp := ?_, overlap := ?_ }, ?_⟩
  · intro a b h
    have := hc.ext _ (hF1 a) _ (hF1 b) fun x hx => iff_of_eq (congrFun h ⟨x, hx⟩)
    exact Subtype.ext ((eqv _ _ _ _ (hF a) (hF b) a.2 b.2).mpr this)
  · intro b hb
    obtain ⟨y, h⟩ := name b hb
    exact ⟨y, funext fun x => propext (h x).symm⟩
  · rintro a ⟨c, h1, h2⟩ b ⟨d, h3, h4⟩
    obtain ⟨e, he, h⟩ := hc.stroke c h1 d h3
    exact ⟨e, he, fun x => (not_congr (and_congr (h2 x) (h4 x))).trans (h x.1 x.2).symm⟩
  · intro a
    obtain ⟨c, hc1, h⟩ := hc.single a.1 a.2
    exact ⟨c, hc1, fun x => Subtype.ext_iff.trans (h x.1 x.2).symm⟩
  · intro a ha
    obtain ⟨q, hq, h⟩ := image a ha
    obtain ⟨b, hb, k⟩ := hc.union q hq
    refine ⟨b, hb, fun x => Iff.trans ?_ (k x.1 x.2).symm⟩
    constructor
    · rintro ⟨z, h1, h2⟩; exact ⟨F z, hF1 z, (h z).mpr h1, h2⟩
    · rintro ⟨c, hc1, h1, h2⟩
      obtain ⟨z, rfl⟩ := onto c hc1
      exact ⟨z, (h z).mp h1, h2⟩
  · intro a ha b hb
    obtain ⟨q, hq, h⟩ := image a ha
    obtain ⟨q', hq', h'⟩ := image b hb
    obtain ⟨s, hs, k⟩ := hc.comp q hq q' hq'
    refine same (inverse s hs) fun x => Iff.trans ?_ (k _ (hF1 x)).symm
    constructor
    · rintro ⟨r, s, x, y, z, t1, t2, p1, p2, p3⟩
      exact ⟨x.1, x.2, y.1, y.2, z.1, z.2, F r, hF1 r, F s, hF1 s, (pairs _ _ _).mpr p1,
        (pairs _ _ _).mpr p2, (pairs _ _ _).mpr p3, (h r).mpr t1, (h' s).mpr t2⟩
    · rintro ⟨x1, h1, x2, h2, x3, h3, d, hd, e, he, p1, p2, p3, t1, t2⟩
      obtain ⟨d, rfl⟩ := onto d hd; obtain ⟨e, rfl⟩ := onto e he
      exact ⟨d, e, ⟨x1, h1⟩, ⟨x2, h2⟩, ⟨x3, h3⟩, (h d).mp t1, (h' e).mp t2,
        (pairs _ _ _).mp p1, (pairs _ _ _).mp p2, (pairs _ _ _).mp p3⟩
  · obtain ⟨q, hq, h⟩ := hc.overlap
    obtain ⟨r, hr, k⟩ := pull q hq
    obtain ⟨q', hq', h'⟩ := hc.hat r hr
    refine same (inverse q' hq') fun x => Iff.trans ?_ (h' _ (hF1 x)).symm
    constructor
    · rintro ⟨a, b, p, c, i, j⟩
      exact ⟨a.1, a.2, b.1, b.2, (pairs _ _ _).mpr p,
        (k a b).mpr ((h _ (hF1 a) _ (hF1 b)).mpr ⟨c.1, c.2, i, j⟩)⟩
    · rintro ⟨a, ha, b, hb, p, t⟩
      obtain ⟨c, hc1, i, j⟩ := (h _ (hF1 ⟨a, ha⟩) _ (hF1 ⟨b, hb⟩)).mp ((k ⟨a, ha⟩ ⟨b, hb⟩).mp t)
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩, (pairs _ _ _).mp p, ⟨c, hc1⟩, i, j⟩
  · exact fun y x => ⟨fun h => ⟨F y, hF1 y, hF y, h⟩, fun ⟨c, _, h1, h2⟩ => by
      show H.T (F y) x.1 x.1
      rw [(eqv _ _ _ _ (hF y) h1 y.2 y.2).mp rfl]; exact h2⟩

end ExactMac.GraphLimit
