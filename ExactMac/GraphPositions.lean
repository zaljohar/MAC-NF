import ExactMac.GraphLanguage

/-! Finite types supply positions, with a bound on the moves already used. -/

namespace ExactMac.GraphLimit
open FirstOrder Language ZFF.EF

/-! ## The structure of a finite comparison -/

structure Place (A : Sorted) where
  p : ℕ
  r : ℕ
  k : ℕ
  xs : Fin p → Option A.points.Point
  ys : Fin p → Option A.sets.Point
  rs : Fin r → A.points.Graph
  qs : Fin r → A.sets.Graph
  agree : tp A.points k xs rs = tp A.sets k ys qs

inductive Item (A : Sorted)
  | pt : A.X → Item A
  | st : {b // A.B b} → Item A
  | rl : {r // A.R r} → Item A
  | ql : {q // A.Q q} → Item A
  | pl : Place A → Item A

variable (A : Sorted)

def itemRels (D : ℕ) : Rels (Item A) where
  S i x := match i, x with
    | 0, .pt _ => True
    | 1, .st _ => True
    | 2, .rl _ => True
    | 3, .ql _ => True
    | _, _ => False
  G k x := match x with
    | .pl p => D ≤ p.k + k
    | _ => False
  T r x y := match r, x, y with
    | .st b, .pt x, .pt _ => b.1 x
    | .rl r, .pt x, .pt y => r.1 x y
    | .ql q, .st b, .st c => q.1 b c
    | _, _, _ => False
  M p x y := match p, x, y with
    | .pl p, .pt x, .st y => ∃ i, p.xs i = some x ∧ p.ys i = some y
    | .pl p, .rl r, .ql q => ∃ i, p.rs i = r ∧ p.qs i = q
    | _, _, _ => False

section inv
variable {A} {D : ℕ}
theorem inv_G {k : ℕ} {x} (h : (itemRels A D).G k x) : ∃ p, x = .pl p ∧ D ≤ p.k + k := by
  cases x with
  | pl p => exact ⟨p, rfl, h⟩
  | _ => exact h.elim

theorem inv_M {p : Place A} {x y} (h : (itemRels A D).M (.pl p) x y) :
    (∃ a b, x = .pt a ∧ y = .st b ∧ ∃ i, p.xs i = some a ∧ p.ys i = some b) ∨
    (∃ r q, x = .rl r ∧ y = .ql q ∧ ∃ i, p.rs i = r ∧ p.qs i = q) := by
  cases x with
  | pt a => cases y with
    | st b => exact Or.inl ⟨a, b, rfl, rfl, h⟩
    | _ => exact h.elim
  | rl r => cases y with
    | ql q => exact Or.inr ⟨r, q, rfl, rfl, h⟩
    | _ => exact h.elim
  | _ => exact h.elim

theorem inv_M0 {p : Place A} {x y} (h : (itemRels A D).M (.pl p) x y)
    (s : (itemRels A D).S 0 x) :
    ∃ a b, x = .pt a ∧ y = .st b ∧ ∃ i, p.xs i = some a ∧ p.ys i = some b := by
  rcases inv_M h with h | ⟨r, q, rfl, _⟩
  · exact h
  · exact s.elim

theorem inv_M2 {p : Place A} {x y} (h : (itemRels A D).M (.pl p) x y)
    (s : (itemRels A D).S 2 x) :
    ∃ r q, x = .rl r ∧ y = .ql q ∧ ∃ i, p.rs i = r ∧ p.qs i = q := by
  rcases inv_M h with ⟨r, q, rfl, _⟩ | h
  · exact s.elim
  · exact h

/-- Old matches persist after a point move. -/
theorem keep_pt {p r d d' : ℕ} {xs ys rs qs a b e e'} (x y) :
    (itemRels A D).M (.pl ⟨p,r,d,xs,ys,rs,qs,e⟩) x y →
    (itemRels A D).M (.pl ⟨p+1,r,d',put a xs,put b ys,rs,qs,e'⟩) x y := by
  intro m
  rcases inv_M m with ⟨u, w, rfl, rfl, i, h1, h2⟩ | ⟨u, w, rfl, rfl, i, h1, h2⟩
  · exact ⟨i.succ, h1, h2⟩
  · exact ⟨i, h1, h2⟩

theorem keep_gr {p r d d' : ℕ} {xs ys rs qs a b e e'} (x y) :
    (itemRels A D).M (.pl ⟨p,r,d,xs,ys,rs,qs,e⟩) x y →
    (itemRels A D).M (.pl ⟨p,r+1,d',xs,ys,put a rs,put b qs,e'⟩) x y := by
  intro m
  rcases inv_M m with ⟨u, w, rfl, rfl, i, h1, h2⟩ | ⟨u, w, rfl, rfl, i, h1, h2⟩
  · exact ⟨i, h1, h2⟩
  · exact ⟨i.succ, h1, h2⟩

theorem s0 {x} (h : (itemRels A D).S 0 x) : ∃ a, x = .pt a := by
  rcases x with a|_|_|_|_ <;> first | exact ⟨a, rfl⟩ | exact h.elim
theorem s1 {x} (h : (itemRels A D).S 1 x) : ∃ a, x = .st a := by
  rcases x with _|a|_|_|_ <;> first | exact ⟨a, rfl⟩ | exact h.elim
theorem s2 {x} (h : (itemRels A D).S 2 x) : ∃ a, x = .rl a := by
  rcases x with _|_|a|_|_ <;> first | exact ⟨a, rfl⟩ | exact h.elim
theorem s3 {x} (h : (itemRels A D).S 3 x) : ∃ a, x = .ql a := by
  rcases x with _|_|_|a|_ <;> first | exact ⟨a, rfl⟩ | exact h.elim
end inv

theorem item_step (D k : ℕ) (hk : k < D) : (itemRels A D).Step k where
  sorts := by
    intro p g x y m
    obtain ⟨p, rfl, _⟩ := inv_G g
    rcases inv_M m with ⟨u, w, rfl, rfl, _⟩ | ⟨u, w, rfl, rfl, _⟩
    · exact Or.inl ⟨trivial, trivial⟩
    · exact Or.inr ⟨trivial, trivial⟩
  same := by
    intro p g x y m x' y' m' s s'
    obtain ⟨p, rfl, _⟩ := inv_G g
    obtain ⟨x, y, rfl, rfl, i, h1, h2⟩ := inv_M0 m s
    obtain ⟨x', y', rfl, rfl, j, h3, h4⟩ := inv_M0 m' s'
    have e := iff_of_eq (congrFun (congrArg (fun d => d.2.1) (sameDiagram p.agree)) (i, j))
    change (p.xs i = p.xs j ↔ p.ys i = p.ys j) at e
    rw [h1, h2, h3, h4, Option.some.injEq, Option.some.injEq] at e
    exact ⟨fun h => congrArg Item.st (e.mp (Item.pt.inj h)),
      fun h => congrArg Item.pt (e.mpr (Item.st.inj h))⟩
  test := by
    intro p g r q n x y m x' y' m' s0 s s'
    obtain ⟨p, rfl, _⟩ := inv_G g
    obtain ⟨r, q, rfl, rfl, l, h5, h6⟩ := inv_M2 n s0
    obtain ⟨x, y, rfl, rfl, i, h1, h2⟩ := inv_M0 m s
    obtain ⟨x', y', rfl, rfl, j, h3, h4⟩ := inv_M0 m' s'
    have e := iff_of_eq (congrFun (congrArg (fun d => d.2.2) (sameDiagram p.agree)) (l, i, j))
    change (probe A.points (p.rs l) (p.xs i) (p.xs j) ↔
      probe A.sets (p.qs l) (p.ys i) (p.ys j)) at e
    rw [h1, h2, h3, h4, h5, h6] at e
    exact e
  forth := by
    intro p g x hx
    obtain ⟨⟨p,r,d,xs,ys,rs,qs,e⟩, rfl, g⟩ := inv_G g
    cases d with
    | zero => change D ≤ 0 + k at g; omega
    | succ d =>
    change D ≤ d + 1 + k at g
    rcases hx with hx | hx
    · obtain ⟨x, rfl⟩ := s0 hx
      obtain ⟨b, hb⟩ := playPoint e (some x)
      cases b with
      | none =>
        have t := iff_of_eq (congrFun (congrArg Prod.fst (sameDiagram hb)) 0)
        change (put (some x) xs 0 = none ↔ put none ys 0 = none) at t
        simp at t
      | some b =>
        exact ⟨.pl ⟨_,_,d,_,_,_,_,hb⟩, .st b, (by change D ≤ d + (k+1); omega),
          ⟨0, rfl, rfl⟩, keep_pt⟩
    · obtain ⟨s, rfl⟩ := s2 hx
      obtain ⟨q, hq⟩ := playGraph e s
      exact ⟨.pl ⟨_,_,d,_,_,_,_,hq⟩, .ql q, (by change D ≤ d + (k+1); omega),
        ⟨0, rfl, rfl⟩, keep_gr⟩
  back := by
    intro p g x hx
    obtain ⟨⟨p,r,d,xs,ys,rs,qs,e⟩, rfl, g⟩ := inv_G g
    cases d with
    | zero => change D ≤ 0 + k at g; omega
    | succ d =>
    change D ≤ d + 1 + k at g
    rcases hx with hx | hx
    · obtain ⟨b, rfl⟩ := s1 hx
      obtain ⟨x, hb⟩ := playPoint e.symm (some b)
      cases x with
      | none =>
        have t := iff_of_eq (congrFun (congrArg Prod.fst (sameDiagram hb)) 0)
        change (put (some b) ys 0 = none ↔ put none xs 0 = none) at t
        simp at t
      | some x =>
        exact ⟨.pl ⟨_,_,d,_,_,_,_,hb.symm⟩, .pt x, (by change D ≤ d + (k+1); omega),
          ⟨0, rfl, rfl⟩, keep_pt⟩
    · obtain ⟨q, rfl⟩ := s3 hx
      obtain ⟨s, hq⟩ := playGraph e.symm q
      exact ⟨.pl ⟨_,_,d,_,_,_,_,hq.symm⟩, .rl s, (by change D ≤ d + (k+1); omega),
        ⟨0, rfl, rfl⟩, keep_gr⟩

section core
variable {A} {D : ℕ}

theorem pr_iff (b : {b // A.B b}) (x y : A.X) :
    (itemRels A D).Pr (.st b) (.pt x) (.pt y) ↔ IsPair b.1 x y := by
  constructor
  · intro h t
    have := h (.pt t) trivial
    rw [Item.pt.injEq, Item.pt.injEq] at this; exact this
  · intro h t ht
    obtain ⟨t, rfl⟩ := s0 ht
    rw [Item.pt.injEq, Item.pt.injEq]; exact h t

theorem item_core (start : tp A.points D Fin.elim0 Fin.elim0 = tp A.sets D Fin.elim0 Fin.elim0) :
    (itemRels A D).Core where
  ext := by
    intro a ha b hb h
    obtain ⟨a, rfl⟩ := s1 ha; obtain ⟨b, rfl⟩ := s1 hb
    exact congrArg _ (Subtype.ext (funext fun x => propext (h (.pt x) trivial)))
  stroke := by
    intro a ha b hb
    obtain ⟨a, rfl⟩ := s1 ha; obtain ⟨b, rfl⟩ := s1 hb
    refine ⟨.st ⟨_, A.stroke a a.2 b b.2⟩, trivial, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := s0 hx; exact Iff.rfl
  single := by
    intro a ha
    obtain ⟨a, rfl⟩ := s0 ha
    refine ⟨.st ⟨_, A.single a⟩, trivial, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := s0 hx
    rw [Item.pt.injEq]; exact Iff.rfl
  loops := by
    intro r hr
    obtain ⟨r, rfl⟩ := s2 hr
    refine ⟨.st ⟨_, A.loops r r.2⟩, trivial, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := s0 hx; exact Iff.rfl
  diagonal := by
    intro r hr
    obtain ⟨c, rfl⟩ := s1 hr
    obtain ⟨r, hr, h⟩ := A.diagonal c c.2
    refine ⟨.rl ⟨r, hr⟩, trivial, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := s0 hx; exact h x
  union := by
    intro q hq
    obtain ⟨q, rfl⟩ := s3 hq
    refine ⟨.st ⟨_, A.union q q.2⟩, trivial, fun x hx => ?_⟩
    obtain ⟨x, rfl⟩ := s0 hx
    constructor
    · rintro ⟨c, h⟩; exact ⟨.st c, trivial, h⟩
    · rintro ⟨c, hc, h⟩; obtain ⟨c, rfl⟩ := s1 hc; exact ⟨c, h⟩
  comp := by
    intro q hq q' hq'
    obtain ⟨q, rfl⟩ := s3 hq; obtain ⟨q', rfl⟩ := s3 hq'
    obtain ⟨s, hs, h⟩ := A.comp q q.2 q' q'.2
    refine ⟨.ql ⟨s, hs⟩, trivial, fun c hc => ?_⟩
    obtain ⟨c, rfl⟩ := s1 hc
    refine (h c).trans ?_
    constructor
    · rintro ⟨x, y, z, d, e, h1, h2, h3, h4⟩
      exact ⟨.pt x, trivial, .pt y, trivial, .pt z, trivial, .st d, trivial, .st e, trivial,
        (pr_iff _ _ _).mpr h1, (pr_iff _ _ _).mpr h2, (pr_iff _ _ _).mpr h3, h4⟩
    · rintro ⟨x, hx, y, hy, z, hz, d, hd, e, he, h1, h2, h3, h4⟩
      obtain ⟨x, rfl⟩ := s0 hx; obtain ⟨y, rfl⟩ := s0 hy; obtain ⟨z, rfl⟩ := s0 hz
      obtain ⟨d, rfl⟩ := s1 hd; obtain ⟨e, rfl⟩ := s1 he
      exact ⟨x, y, z, d, e, (pr_iff _ _ _).mp h1, (pr_iff _ _ _).mp h2,
        (pr_iff _ _ _).mp h3, h4⟩
  overlap := by
    obtain ⟨q, hq, h⟩ := A.overlap
    refine ⟨.ql ⟨q, hq⟩, trivial, fun b hb c hc => ?_⟩
    obtain ⟨b, rfl⟩ := s1 hb; obtain ⟨c, rfl⟩ := s1 hc
    refine (h b c).trans ?_
    constructor
    · rintro ⟨x, h⟩; exact ⟨.pt x, trivial, h⟩
    · rintro ⟨x, hx, h⟩; obtain ⟨x, rfl⟩ := s0 hx; exact ⟨x, h⟩
  hat := by
    intro r hr
    obtain ⟨r, rfl⟩ := s2 hr
    obtain ⟨q, hq, h⟩ := A.hat r r.2
    refine ⟨.ql ⟨q, hq⟩, trivial, fun b hb => ?_⟩
    obtain ⟨b, rfl⟩ := s1 hb
    refine (h b).trans ?_
    constructor
    · rintro ⟨x, y, h1, h2⟩
      exact ⟨.pt x, trivial, .pt y, trivial, (pr_iff _ _ _).mpr h1, h2⟩
    · rintro ⟨x, hx, y, hy, h1, h2⟩
      obtain ⟨x, rfl⟩ := s0 hx; obtain ⟨y, rfl⟩ := s0 hy
      exact ⟨x, y, (pr_iff _ _ _).mp h1, h2⟩
  start := ⟨.pl ⟨0, 0, D, _, _, _, _, start⟩, Nat.le_refl D⟩
  apart := by
    rintro (_|_|_|_|_) <;> exact ⟨fun h => by first | exact h.1 | exact h.2,
      fun h => by first | exact h.1 | exact h.2⟩
end core

end ExactMac.GraphLimit
