import ZFF.Incidence
import Std

/-! One round requests the same ambient element in each role, from both sides.
    Responses have separate roles. In particular there is no operation
    identifying an element as a point with its use as a graph. -/
namespace ZFF
universe u v
variable {M : Type u}

structure Board (M : Type u) where
  pt : M → M → Prop
  rel : M → M → Prop

namespace Board
variable {B : Base M} {S P : M}
structure Valid (B : Base M) (S P : M) (b : Board M) : Prop where
  points : ∀ x y, b.pt x y → B.mem x S ∧ B.mem y P
  equal : ∀ x y z w, b.pt x y → b.pt z w → (x = z ↔ y = w)
  test : ∀ R Q x y z w, b.rel R Q → b.pt x y → b.pt z w →
    (Edge B R x z ↔ Edge B Q y w)

structure Extends (b c : Board M) : Prop where
  pt : ∀ x y, b.pt x y → c.pt x y
  rel : ∀ x y, b.rel x y → c.rel x y

theorem Extends.refl (b : Board M) : Extends b b := ⟨fun _ _ h => h, fun _ _ h => h⟩

theorem Extends.trans {b c d : Board M} (h : Extends b c) (k : Extends c d) :
    Extends b d := ⟨fun x y e => k.pt x y (h.pt x y e),fun x y e => k.rel x y (h.rel x y e)⟩

def Answers (B : Base M) (S P : M) (b : Board M) (x a d r q : M) : Prop :=
  (B.mem x S → b.pt x a) ∧ (B.mem x P → b.pt d x) ∧ b.rel x r ∧ b.rel q x

def Wins (B : Base M) (S P : M) : Nat → Board M → Prop
  | 0, b => Valid B S P b
  | n+1, b => Valid B S P b ∧ ∀ x, ∃ c a d r q,
      Extends b c ∧ Answers B S P c x a d r q ∧ Wins B S P n c

theorem Wins.valid {n : Nat} {b : Board M} (h : Wins B S P n b) : Valid B S P b := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

def nil (M : Type u) : Board M := ⟨fun _ _ => False, fun _ _ => False⟩
end Board

/-- A finite-depth instance has a genuine pure ZF model as arena. -/
structure Instance (n : Nat) where
  M : Type u
  B : Base M
  S : M
  P : M
  zf : ZF B
  pow : ∀ x, B.mem x P ↔ Sub B x S
  win : Board.Wins B S P n (Board.nil M)

structure Strategy (B : Base M) (S P : M) (I : Type v) where
  atIndex : I → Board M
  start : I
  valid : ∀ i, Board.Valid B S P (atIndex i)
  step : ∀ i x, ∃ j a d r q,
    Board.Extends (atIndex i) (atIndex j) ∧ Board.Answers B S P (atIndex j) x a d r q

namespace Strategy
variable {I : Type v} {B : Base M} {S P : M} (G : Strategy B S P I)
open Board

def Covered (b : Board M) (x : M) (l : List M) : Prop :=
  ∃ a d r q, a ∈ l ∧ d ∈ l ∧ r ∈ l ∧ q ∈ l ∧ Answers B S P b x a d r q

theorem covered_mono {b c : Board M} {x : M} {l k : List M}
    (h : Covered (B:=B) (S:=S) (P:=P) b x l)
    (e : Extends b c) (u : ∀ t, t ∈ l → t ∈ k) :
    Covered (B:=B) (S:=S) (P:=P) c x k := by
  obtain ⟨a,d,r,q,ha,hd,hr,hq,hf,hb,h1,h2⟩ := h
  exact ⟨a,d,r,q,u _ ha,u _ hd,u _ hr,u _ hq,fun hx => e.pt _ _ (hf hx),
    fun hx => e.pt _ _ (hb hx),e.rel _ _ h1,e.rel _ _ h2⟩

theorem batch (i : I) (l : List M) :
    ∃ j k, Extends (G.atIndex i) (G.atIndex j) ∧
        ∀ x ∈ l, Covered (B:=B) (S:=S) (P:=P) (G.atIndex j) x k := by
  induction l generalizing i with
  | nil => exact ⟨i, [], .refl _, by simp⟩
  | cons x l ih =>
    obtain ⟨j,a,d,r,q,h,ans⟩ := G.step i x
    obtain ⟨k,L,e,u⟩ := ih j
    refine ⟨k,[a,d,r,q] ++ L, h.trans e, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · apply covered_mono (l := [a,d,r,q]) _ e (fun _ hv => List.mem_append.mpr (.inl hv))
      exact ⟨a,d,r,q,by simp,by simp,by simp,by simp,ans⟩
    · exact covered_mono (u _ ht) (.refl _) (fun _ hv => List.mem_append.mpr (.inr hv))

def words (L : List M) : Nat → List (List M)
  | 0 => [[]]
  | n+1 => [] :: L.flatMap (fun a => (words L n).map (fun l => a :: l))

theorem mem_words (L l : List M) (n : Nat) (hl : ∀ x ∈ l, x ∈ L)
    (h : l.length ≤ n) : l ∈ words L n := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this,words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons x t =>
      simp only [List.length_cons] at h
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨x, hl x (by simp), List.mem_map.mpr
          ⟨t,ih t (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by omega),rfl⟩⟩))

def expand (f : Nat → List M → M) (n : Nat) (l : List M) : List M :=
  (List.range (n+1)).flatMap (fun i => (words l n).map (f i))

structure Stage (I : Type v) (M : Type u) where
  i : I
  l : List M

variable (f : Nat → List M → M)

def Next (n : Nat) (s t : Stage I M) : Prop :=
  Extends (G.atIndex s.i) (G.atIndex t.i) ∧
  (∀ x ∈ s.l, x ∈ t.l) ∧
  (∀ x ∈ expand f n s.l, x ∈ t.l) ∧
  (∀ x ∈ s.l, Covered (B:=B) (S:=S) (P:=P) (G.atIndex t.i) x t.l)

theorem next_exists (n : Nat) (s : Stage I M) : ∃ t, G.Next f n s t := by
  obtain ⟨j,k,h,c⟩ := G.batch s.i s.l
  refine ⟨⟨j,s.l ++ expand f n s.l ++ k⟩,h,?_,?_,?_⟩
  · exact fun _ hx => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl hx)))
  · exact fun _ hx => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr hx)))
  · exact fun x hx => covered_mono (c _ hx) (.refl _)
      (fun _ hv => List.mem_append.mpr (.inr hv))

noncomputable def stages : Nat → Stage I M
  | 0 => ⟨G.start,[S,P]⟩
  | n+1 => Classical.choose (G.next_exists f n (stages n))

theorem grows (n : Nat) : G.Next f n (G.stages f n) (G.stages f (n+1)) := by
  rw [stages]
  exact Classical.choose_spec (G.next_exists f n _)

theorem monotone {n m : Nat} (h : n ≤ m) :
    Extends (G.atIndex (G.stages f n).i) (G.atIndex (G.stages f m).i) ∧
    ∀ x ∈ (G.stages f n).l, x ∈ (G.stages f m).l := by
  induction h with
  | refl => exact ⟨.refl _,fun _ hx => hx⟩
  | @step m h ih =>
    obtain ⟨e,u,_⟩ := G.grows f m
    exact ⟨ih.1.trans e,fun x hx => u x (ih.2 x hx)⟩

def inside (x : M) : Prop := ∃ n, x ∈ (G.stages f n).l

theorem collect (l : List M) (h : ∀ x ∈ l, G.inside f x) :
    ∃ n, ∀ x ∈ l, x ∈ (G.stages f n).l := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons x l ih =>
    obtain ⟨i,hi⟩ := h x (by simp)
    obtain ⟨j,hj⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨i+j, fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact (G.monotone f (n:=i) (by omega)).2 _ hi
    · exact (G.monotone f (n:=j) (by omega)).2 _ (hj t ht)

theorem closed_under (k : Nat) (l : List M) (h : ∀ x ∈ l, G.inside f x) :
    G.inside f (f k l) := by
  obtain ⟨i,hi⟩ := G.collect f l h
  let n := i+k+l.length
  refine ⟨n+1, (G.grows f n).2.2.1 _ ?_⟩
  apply List.mem_flatMap.mpr
  exact ⟨k,List.mem_range.mpr (by unfold n; omega),List.mem_map.mpr
    ⟨l, mem_words _ l n (fun x hx => (G.monotone f (n:=i) (m:=n)
       (by unfold n; omega)).2 _ (hi x hx)) (by unfold n; omega), rfl⟩⟩

def limit : Board M where
  pt x y := ∃ n, (G.atIndex (G.stages f n).i).pt x y
  rel x y := ∃ n, (G.atIndex (G.stages f n).i).rel x y

theorem valid_limit : Valid B S P (G.limit f) := by
  constructor
  · rintro x y ⟨n,h⟩
    exact (G.valid _).points _ _ h
  · rintro x y z w ⟨i,h⟩ ⟨j,k⟩
    exact (G.valid (G.stages f (i+j)).i).equal x y z w
      ((G.monotone f (n:=i) (by omega)).1.pt x y h)
      ((G.monotone f (n:=j) (by omega)).1.pt z w k)
  · rintro R Q x y z w ⟨i,h⟩ ⟨j,k⟩ ⟨l,t⟩
    exact (G.valid (G.stages f (i+j+l)).i).test R Q x y z w
      ((G.monotone f (n:=i) (by omega)).1.rel R Q h)
      ((G.monotone f (n:=j) (by omega)).1.pt x y k)
      ((G.monotone f (n:=l) (by omega)).1.pt z w t)

theorem complete (x : Subtype (G.inside f)) :
    ∃ a d r q : Subtype (G.inside f),
      Answers B S P (G.limit f) x.val a.val d.val r.val q.val := by
  obtain ⟨n,h⟩ := x.property
  obtain ⟨a,d,r,q,ha,hd,hr,hq,h1,h2,h3,h4⟩ := (G.grows f n).2.2.2 _ h
  exact ⟨⟨a,n+1,ha⟩,⟨d,n+1,hd⟩,⟨r,n+1,hr⟩,⟨q,n+1,hq⟩,
    fun h => ⟨n+1,h1 h⟩,fun h => ⟨n+1,h2 h⟩,⟨n+1,h3⟩,⟨n+1,h4⟩⟩

end Strategy
end ZFF
