import ZFF.Game
import ZFF.Pigeonhole

/-!
Finite game types of the incidence structure of points and graph codes.

A point play may pass. The pass is distinguished from all actual points.
Graph plays retain only the answers they give on pairs of points. No equality
on the graph sort or comparison between the two sorts is tested.
-/

namespace ZFF.EF

universe u v w z

structure Frame where
  Point : Type u
  Graph : Type v
  edge : Graph → Point → Point → Prop

variable {M : Type u}

abbrev arena (B : Base M) (T : M) : Frame.{u,u} :=
  ⟨{x // B.mem x T}, M, fun R x y => Edge B R x.val y.val⟩

def put {α : Type u} {p : Nat} (x : α) (xs : Fin p → α) : Fin (p+1) → α :=
  Fin.cases x xs

@[simp] theorem put_zero {α : Type u} {p : Nat} (x : α) (xs : Fin p → α) :
    put x xs 0 = x := Fin.cases_zero

@[simp] theorem put_succ {α : Type u} {p : Nat} (x : α) (xs : Fin p → α)
    (i : Fin p) : put x xs i.succ = xs i := Fin.cases_succ i

abbrev Diagram (p r : Nat) : Type :=
  (Fin p → Prop) × ((Fin p × Fin p) → Prop) × ((Fin r × Fin p × Fin p) → Prop)

def probe (D : Frame) (R : D.Graph) : Option D.Point → Option D.Point → Prop
  | some x, some y => D.edge R x y
  | _, _ => False

variable {p r k : Nat}

def diagram (D : Frame) (xs : Fin p → Option D.Point) (rs : Fin r → D.Graph) :
    Diagram p r :=
  ⟨fun i => xs i = none,
   fun ij => xs ij.1 = xs ij.2,
   fun kij => probe D (rs kij.1) (xs kij.2.1) (xs kij.2.2)⟩

/-- Atomic diagram followed, when depth permits, by the two sets of possible
one-move extension types. The palette does not depend on the carrier. -/
def Ty : Nat → Nat → Nat → Type
  | 0, p, r => Diagram p r
  | k+1, p, r => Diagram p r × (Ty k (p+1) r → Prop) × (Ty k p (r+1) → Prop)

def tp (D : Frame) : (k : Nat) → {p r : Nat} →
    (Fin p → Option D.Point) → (Fin r → D.Graph) → Ty k p r
  | 0, _, _, xs, rs => diagram D xs rs
  | k+1, _, _, xs, rs =>
    ⟨diagram D xs rs,
     fun t => ∃ a, t = tp D k (put a xs) rs,
     fun t => ∃ R, t = tp D k xs (put R rs)⟩

private theorem prodCover {α β : Type} (ha : FiniteCover α) (hb : FiniteCover β) :
    FiniteCover (α × β) := by
  obtain ⟨as, h⟩ := ha
  obtain ⟨bs, g⟩ := hb
  refine ⟨as.flatMap (fun a => bs.map (fun b => (a,b))), ?_⟩
  rintro ⟨a,b⟩
  exact List.mem_flatMap.mpr ⟨a, h a, List.mem_map.mpr ⟨b, g b, rfl⟩⟩

private theorem finiteDiagram (p r : Nat) : FiniteCover (Diagram p r) := by
  have hp : FiniteCover (Fin p) := ⟨List.finRange p, List.mem_finRange⟩
  have hr : FiniteCover (Fin r) := ⟨List.finRange r, List.mem_finRange⟩
  have hpp := prodCover hp hp
  exact prodCover hp.predicates (prodCover hpp.predicates (prodCover hr hpp).predicates)

theorem finiteType (k p r : Nat) : FiniteCover (Ty k p r) := by
  induction k generalizing p r with
  | zero => exact finiteDiagram p r
  | succ k ih =>
    exact prodCover (finiteDiagram p r)
      (prodCover (ih (p+1) r).predicates (ih p (r+1)).predicates)

abbrev Color (n : Nat) : Type := Ty (4*n) 0 0

theorem finiteColor (n : Nat) : FiniteCover (Color n) := finiteType (4*n) 0 0

def color (n : Nat) (D : Frame) : Color n := tp D (4*n) Fin.elim0 Fin.elim0

section Comparison

variable {D : Frame.{u,v}} {E : Frame.{w,z}}
  {xs : Fin p → Option D.Point} {ys : Fin p → Option E.Point}
  {rs : Fin r → D.Graph} {qs : Fin r → E.Graph}

theorem sameDiagram (h : tp D k xs rs = tp E k ys qs) :
    diagram D xs rs = diagram E ys qs := by
  cases k with
  | zero => exact h
  | succ n => exact congrArg Prod.fst h

theorem playPoint (h : tp D (k+1) xs rs = tp E (k+1) ys qs) (a : Option D.Point) :
    ∃ b, tp D k (put a xs) rs = tp E k (put b ys) qs := by
  have hu : (tp E (k+1) ys qs).2.1 (tp D k (put a xs) rs) := by
    rw [← h]
    exact ⟨a, rfl⟩
  exact hu

theorem playGraph (h : tp D (k+1) xs rs = tp E (k+1) ys qs) (R : D.Graph) :
    ∃ Q, tp D k xs (put R rs) = tp E k ys (put Q qs) := by
  have hu : (tp E (k+1) ys qs).2.2 (tp D k xs (put R rs)) := by
    rw [← h]
    exact ⟨R, rfl⟩
  exact hu

end Comparison

section Game

variable {B : Base M} {S P : M}

abbrev Plays (B : Base M) (T : M) (p : Nat) := Fin p → Option {x // B.mem x T}

def board (xs : Plays B S p) (ys : Plays B P p) (rs qs : Fin r → M) : Board M where
  pt x y := ∃ (i : Fin p) (a : {x // B.mem x S}) (b : {y // B.mem y P}),
    xs i = some a ∧ ys i = some b ∧ a.val = x ∧ b.val = y
  rel R Q := ∃ i : Fin r, rs i = R ∧ qs i = Q

variable {xs : Plays B S p} {ys : Plays B P p} {rs qs : Fin r → M}

theorem valid (h : tp (arena B S) k xs rs = tp (arena B P) k ys qs) :
    Board.Valid B S P (board xs ys rs qs) := by
  have e := sameDiagram h
  constructor
  · rintro _ _ ⟨i,a,b,_,_,rfl,rfl⟩
    exact ⟨a.property,b.property⟩
  · rintro _ _ _ _ ⟨i,a,b,ha,hb,rfl,rfl⟩ ⟨j,c,d,hc,hd,rfl,rfl⟩
    have eq : xs i = xs j ↔ ys i = ys j :=
      Iff.of_eq (congrFun (congrArg (fun d => d.2.1) e) (i,j))
    rw [ha, hb, hc, hd, Option.some.injEq, Option.some.injEq] at eq
    exact ⟨fun e => congrArg Subtype.val (eq.mp (Subtype.ext e)),
           fun e => congrArg Subtype.val (eq.mpr (Subtype.ext e))⟩
  · rintro _ _ _ _ _ _ ⟨l,rfl,rfl⟩ ⟨i,a,b,ha,hb,rfl,rfl⟩ ⟨j,c,d,hc,hd,rfl,rfl⟩
    have eq : probe (arena B S) (rs l) (xs i) (xs j) ↔
              probe (arena B P) (qs l) (ys i) (ys j) :=
      Iff.of_eq (congrFun (congrArg (fun d => d.2.2) e) (l,i,j))
    rw [ha,hb,hc,hd] at eq
    exact eq

theorem extendPoint (a : Option {x // B.mem x S}) (b : Option {y // B.mem y P}) :
    Board.Extends (board xs ys rs qs) (board (put a xs) (put b ys) rs qs) := by
  constructor
  · rintro _ _ ⟨i,x,y,hx,hy,rfl,rfl⟩
    exact ⟨i.succ,x,y,by simpa using hx,by simpa using hy,rfl,rfl⟩
  · exact fun _ _ h => h

theorem extendGraph (R Q : M) :
    Board.Extends (board xs ys rs qs) (board xs ys (put R rs) (put Q qs)) := by
  constructor
  · exact fun _ _ h => h
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨i.succ, put_succ _ _ _, put_succ _ _ _⟩

noncomputable def attempt (B : Base M) (T x : M) : Option {a // B.mem a T} := by
  classical
  exact if h : B.mem x T then some ⟨x,h⟩ else none

def response (x : M) : Option {a // B.mem a P} → M
  | none => x
  | some y => y.val

theorem atHead {x : M} {v : Option {y // B.mem y P}}
    (h : tp (arena B S) k (put (attempt B S x) xs) rs =
      tp (arena B P) k (put v ys) qs) (hx : B.mem x S) :
    (board (put (attempt B S x) xs) (put v ys) rs qs).pt x (response x v) := by
  have ha : attempt B S x = some ⟨x,hx⟩ := by simp [attempt,hx]
  cases v with
  | none =>
    have e := sameDiagram h
    have test : put (attempt B S x) xs 0 = none ↔ put none ys 0 = none :=
      Iff.of_eq (congrFun (congrArg Prod.fst e) 0)
    simp [ha] at test
  | some y =>
    exact ⟨0, ⟨x,hx⟩, y, by simp [ha], put_zero _ _, rfl, rfl⟩

theorem reversePoint {x y : M} (h : (board ys xs qs rs).pt y x) :
    (board xs ys rs qs).pt x y := by
  obtain ⟨i,a,b,ha,hb,rfl,rfl⟩ := h
  exact ⟨i,b,a,hb,ha,rfl,rfl⟩

theorem winsFrom {n : Nat}
    (h : tp (arena B S) (4*n) xs rs = tp (arena B P) (4*n) ys qs) :
    Board.Wins B S P n (board xs ys rs qs) := by
  induction n generalizing p r with
  | zero => exact valid h
  | succ n ih =>
    refine ⟨valid h, ?_⟩
    intro x
    rw [Nat.mul_succ] at h
    obtain ⟨a,h1⟩ := playPoint h (attempt B S x)
    obtain ⟨d,h2⟩ := playPoint h1.symm (attempt B P x)
    obtain ⟨R,h3⟩ := playGraph h2.symm x
    obtain ⟨Q,h4⟩ := playGraph h3.symm x
    let s := attempt B S x
    let t := attempt B P x
    let b₁ := board (put s xs) (put a ys) rs qs
    let b₂ := board (put d (put s xs)) (put t (put a ys)) rs qs
    let b₃ := board (put d (put s xs)) (put t (put a ys)) (put x rs) (put R qs)
    let b₄ := board (put d (put s xs)) (put t (put a ys))
      (put Q (put x rs)) (put x (put R qs))
    have e₁ : Board.Extends (board xs ys rs qs) b₁ := extendPoint s a
    have e₂ : Board.Extends b₁ b₂ := extendPoint d t
    have e₃ : Board.Extends b₂ b₃ := extendGraph x R
    have e₄ : Board.Extends b₃ b₄ := extendGraph Q x
    have late := e₃.trans e₄
    refine ⟨b₄, response x a, response x d, R, Q, e₁.trans (e₂.trans late),
      ⟨?_, ?_, ?_, ?_⟩, ih h4.symm⟩
    · exact fun hx => (e₂.trans late).pt _ _ (atHead h1 hx)
    · exact fun hx => late.pt _ _ (reversePoint (atHead h2 hx))
    · exact e₄.rel _ _ ⟨0, put_zero _ _, put_zero _ _⟩
    · exact ⟨0, put_zero _ _, put_zero _ _⟩

theorem wins {n : Nat} (h : color n (arena B S) = color n (arena B P)) :
    Board.Wins B S P n (Board.nil M) := by
  have hb : board (B := B) (S := S) (P := P) (p := 0) (r := 0)
      Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0 = Board.nil M := by
    unfold board Board.nil
    congr 1
    · funext x y
      apply propext
      exact ⟨fun ⟨i,_⟩ => Fin.elim0 i, False.elim⟩
    · funext R Q
      apply propext
      exact ⟨fun ⟨i,_⟩ => Fin.elim0 i, False.elim⟩
  rw [← hb]
  exact winsFrom h

end Game

/-- A point bijection preserving the *family* of graphs in both directions.
No function choosing representatives for graph codes is needed. -/
structure Transport (D : Frame.{u,v}) (E : Frame.{w,z}) where
  f : D.Point → E.Point
  inject : Function.Injective f
  onto : Function.Surjective f
  forward : ∀ R, ∃ Q, ∀ x y, D.edge R x y ↔ E.edge Q (f x) (f y)
  backward : ∀ Q, ∃ R, ∀ x y, D.edge R x y ↔ E.edge Q (f x) (f y)

namespace Transport
variable {D : Frame.{u,v}} {E : Frame.{w,z}}
  {xs : Fin p → Option D.Point} {ys : Fin p → Option E.Point}
  {rs : Fin r → D.Graph} {qs : Fin r → E.Graph}
  (T : Transport D E)

theorem map_injective : Function.Injective (Option.map T.f) := by
  intro a b h
  cases a <;> cases b <;> simp_all
  exact T.inject h

theorem map_onto : Function.Surjective (Option.map T.f) := by
  intro b
  cases b with
  | none => exact ⟨none, rfl⟩
  | some y =>
    obtain ⟨x,rfl⟩ := T.onto y
    exact ⟨some x, rfl⟩

theorem preserves_diagram (hp : ∀ i, (xs i).map T.f = ys i)
    (hr : ∀ j x y, D.edge (rs j) x y ↔ E.edge (qs j) (T.f x) (T.f y)) :
    diagram D xs rs = diagram E ys qs := by
  unfold diagram
  congr 1
  · funext i
    rw [← hp i]
    cases xs i <;> simp
  · congr 1
    · funext ij
      rw [← hp ij.1, ← hp ij.2]
      exact propext ⟨congrArg (Option.map T.f), fun h => T.map_injective h⟩
    · funext kij
      rw [← hp kij.2.1, ← hp kij.2.2]
      cases xs kij.2.1 <;> cases xs kij.2.2 <;> simp [probe, hr]

theorem preserves_type (k : Nat)
    (hp : ∀ i, (xs i).map T.f = ys i)
    (hr : ∀ j x y, D.edge (rs j) x y ↔ E.edge (qs j) (T.f x) (T.f y)) :
    tp D k xs rs = tp E k ys qs := by
  induction k generalizing p r with
  | zero => exact T.preserves_diagram hp hr
  | succ n ih =>
    have point_step (a : Option D.Point) :
        tp D n (put a xs) rs = tp E n (put (a.map T.f) ys) qs := by
      refine ih ?_ hr
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ i => simpa using hp i
    have graph_step (R : D.Graph) (Q : E.Graph)
        (e : ∀ x y, D.edge R x y ↔ E.edge Q (T.f x) (T.f y)) :
        tp D n xs (put R rs) = tp E n ys (put Q qs) := by
      refine ih hp ?_
      intro i
      cases i using Fin.cases with
      | zero => simpa using e
      | succ i => simpa using hr i
    rw [tp, tp]
    refine Prod.ext (T.preserves_diagram hp hr) (Prod.ext ?_ ?_)
    · funext c
      apply propext
      constructor
      · rintro ⟨a,ha⟩
        exact ⟨a.map T.f, ha.trans (point_step a)⟩
      · rintro ⟨b,hb⟩
        obtain ⟨a,rfl⟩ := T.map_onto b
        exact ⟨a, hb.trans (point_step a).symm⟩
    · funext c
      apply propext
      constructor
      · rintro ⟨R,hR⟩
        obtain ⟨Q,e⟩ := T.forward R
        exact ⟨Q,hR.trans (graph_step R Q e)⟩
      · rintro ⟨Q,hQ⟩
        obtain ⟨R,e⟩ := T.backward Q
        exact ⟨R,hQ.trans (graph_step R Q e).symm⟩

theorem colorEq (T : Transport D E) (n : Nat) : color n D = color n E := by
  unfold color
  exact T.preserves_type _ (fun i => Fin.elim0 i) (fun j => Fin.elim0 j)

def refl (D : Frame) : Transport D D where
  f := id
  inject := fun _ _ h => h
  onto := fun x => ⟨x, rfl⟩
  forward R := ⟨R, fun _ _ => Iff.rfl⟩
  backward Q := ⟨Q, fun _ _ => Iff.rfl⟩

noncomputable def symm (T : Transport D E) : Transport E D := by
  let f : E.Point → D.Point := fun x => Classical.choose (T.onto x)
  have hf : ∀ x, T.f (f x) = x := fun x => Classical.choose_spec (T.onto x)
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro x y h
    exact (hf x).symm.trans ((congrArg T.f h).trans (hf y))
  · exact fun x => ⟨T.f x, T.inject (hf _)⟩
  · intro Q
    obtain ⟨R,h⟩ := T.backward Q
    refine ⟨R, fun x y => ?_⟩
    simpa only [hf] using (h (f x) (f y)).symm
  · intro R
    obtain ⟨Q,h⟩ := T.forward R
    refine ⟨Q, fun x y => ?_⟩
    simpa only [hf] using (h (f x) (f y)).symm

def trans {F : Frame} (T : Transport D E) (U : Transport E F) : Transport D F where
  f x := U.f (T.f x)
  inject _ _ he := T.inject (U.inject he)
  onto z := by
    obtain ⟨y,rfl⟩ := U.onto z
    obtain ⟨x,rfl⟩ := T.onto y
    exact ⟨x,rfl⟩
  forward R := by
    obtain ⟨Q,h⟩ := T.forward R
    obtain ⟨J,k⟩ := U.forward Q
    exact ⟨J, fun x y => (h x y).trans (k (T.f x) (T.f y))⟩
  backward J := by
    obtain ⟨Q,k⟩ := U.backward J
    obtain ⟨R,h⟩ := T.backward Q
    exact ⟨R, fun x y => (h x y).trans (k (T.f x) (T.f y))⟩

end Transport

end ZFF.EF
