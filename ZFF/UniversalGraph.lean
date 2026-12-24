import Std

/-!
# A graph on a palette

A page is a catalogue of all previous vertices. The disjoint sum defining
a new page retains the old catalogue and appends all possible new entries.
A label from the previous page can be used to tag the image of a vertex.
-/
namespace ZFF.Universal
universe u

structure Entry (C A : Type u) where
  shade : C
  label : Nat ⊕ A
  accepts : A → Prop

def Page (C : Type u) : Nat → Type u
  | 0 => PEmpty
  | n+1 => Page C n ⊕ Entry C (Page C n)

structure W (C : Type u) where
  time : Nat
  data : Entry C (Page C time)

variable {C : Type u}

def color (x : W C) : C := x.data.shade

def readPage : (n : Nat) → Page C n → W C
  | 0, j => nomatch j
  | n+1, .inl j => readPage n j
  | n+1, .inr e => ⟨n,e⟩

theorem earlier : ∀ n, ∀ j : Page C n, (readPage n j).time < n := by
  intro n
  induction n with
  | zero => intro j; cases j
  | succ n ih =>
    rintro (j|e)
    · exact Nat.lt_succ_of_lt (ih j)
    · exact Nat.lt_succ_self n

theorem listed (n : Nat) (x : W C) (h : x.time < n) :
    ∃ j : Page C n, readPage n j = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : x.time = n
    · cases x with
      | mk k d =>
        change k = n at e
        subst k
        exact ⟨.inr d,rfl⟩
    · obtain ⟨j,hj⟩ := ih (by omega)
      exact ⟨.inl j,hj⟩

def readTag (x : W C) : Option (W C) :=
  x.data.label.elim (fun _ => none) (fun j => some (readPage x.time j))

def names (x y : W C) : Prop :=
  ∃ j : Page C x.time, readPage x.time j = y ∧ x.data.accepts j

theorem names_lt {x y : W C} (h : names x y) : y.time < x.time := by
  obtain ⟨j,rfl,_⟩ := h
  exact earlier x.time j

variable (K : C → C → Prop)

def edge (x y : W C) : Prop := K (color x) (color y) ∧ (names x y ∨ names y x)

theorem edge_ok {x y : W C} (e : edge K x y) : K (color x) (color y) := e.1

theorem same {x y : W C} (h : x.time = y.time) : ¬ edge K x y := by
  rintro ⟨_,h'|h'⟩ <;> have := names_lt h' <;> omega

theorem symm (ks : ∀ a b, K a b → K b a) {x y : W C} (h : edge K x y) :
    edge K y x := ⟨ks _ _ h.1,h.2.symm⟩

def born (n : Nat) (c : C) (tag : Nat ⊕ Page C n) (P : W C → Prop) : W C :=
  ⟨n,⟨c,tag,fun j => P (readPage n j)⟩⟩

theorem born_spec (n : Nat) (c : C) (tag : Nat ⊕ Page C n) (P : W C → Prop)
    (w : W C) (hw : w.time < n) :
    edge K (born n c tag P) w ↔ K c (color w) ∧ P w := by
  constructor
  · rintro ⟨hc,⟨j,rfl,hp⟩|h⟩
    · exact ⟨hc,hp⟩
    · exact False.elim (Nat.lt_asymm hw (names_lt h))
  · rintro ⟨hc,hp⟩
    obtain ⟨j,rfl⟩ := listed n w hw
    exact ⟨hc,.inl ⟨j,rfl,hp⟩⟩

theorem cutoff (L : List (W C)) : ∃ n, ∀ x ∈ L, x.time < n := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons x L ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨x.time+n+1, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl|h
    · omega
    · have := hn y h
      omega

theorem fresh (_ks : ∀ a b, K a b → K b a) (c : C) (L : List (W C))
    (P : W C → Prop) :
    ∃ v, color v = c ∧ v ∉ L ∧ ∀ w, w ∈ L → (edge K v w ↔ K c (color w) ∧ P w) := by
  obtain ⟨n,hn⟩ := cutoff L
  exact ⟨born n c (.inl 0) P,rfl,fun h => Nat.lt_irrefl n (hn _ h),
    fun w hw => born_spec K n c _ P w (hn w hw)⟩

theorem fresh_copy (ks : ∀ a b, K a b → K b a) (L : List (W C)) (v : W C) :
    ∃ u, u ≠ v ∧ u ∉ L ∧ color u = color v ∧ ∀ w ∈ L, edge K u w ↔ edge K v w := by
  obtain ⟨u,hu,hn,hp⟩ := fresh K ks (color v) (v::L) (edge K v)
  simp only [List.mem_cons, not_or] at hn
  exact ⟨u,hn.1,hn.2,hu,fun w hw => (hp w (List.mem_cons_of_mem _ hw)).trans
    ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩⟩

structure Auto where
  toFun : W C → W C
  invFun : W C → W C
  left : ∀ x, invFun (toFun x) = x
  right : ∀ x, toFun (invFun x) = x
  colors : ∀ x, color (toFun x) = color x
  adj : ∀ x y, edge K (toFun x) (toFun y) ↔ edge K x y

namespace Auto
variable {K}

def mul (g h : Auto K) : Auto K where
  toFun x := g.toFun (h.toFun x)
  invFun x := h.invFun (g.invFun x)
  left x := by rw [g.left,h.left]
  right x := by rw [h.right,g.right]
  colors x := (g.colors _).trans (h.colors x)
  adj x y := (g.adj _ _).trans (h.adj x y)

def inv (g : Auto K) : Auto K where
  toFun := g.invFun
  invFun := g.toFun
  left := g.right
  right := g.left
  colors x := by have k := g.colors (g.invFun x); rw [g.right] at k; exact k.symm
  adj x y := by
    have k := g.adj (g.invFun x) (g.invFun y)
    rw [g.right,g.right] at k
    exact k.symm

end Auto

structure Match (R : C → C → Prop) (T : W C → W C → Prop) : Prop where
  colors : ∀ {x y}, T x y → R (color x) (color y)
  one : ∀ {x y z w}, T x y → T z w → (x = z ↔ y = w)
  adj : ∀ {x y z w}, T x y → T z w → (edge K x z ↔ edge K y w)


private structure Part (R : C → C → Prop) where
  rel : W C → W C → Prop
  good : Match K R rel
  bound : ∃ m, ∀ x y, rel x y → x.time < m ∧ y.time < m

namespace Part
variable {K} {R : C → C → Prop}

private def flip (p : Part K R) : Part K (fun a b => R b a) where
  rel x y := p.rel y x
  good := {
    colors := fun h => p.good.colors h
    one := fun h j => (p.good.one h j).symm
    adj := fun h j => (p.good.adj h j).symm }
  bound := by
    obtain ⟨m,hm⟩ := p.bound
    exact ⟨m, fun _ _ h => (hm _ _ h).symm⟩

private def includes (p q : Part K R) : Prop :=
  ∀ x y, p.rel x y → q.rel x y

private def covers (n : Nat) (q : Part K R) : Prop :=
  ∀ x, x.time = n → (∃ c, R (color x) c) → ∃ y, q.rel x y

private theorem advance (ks : ∀ a b, K a b → K b a)
    (kr : ∀ a b c d, R a b → R c d → (K a c ↔ K b d))
    (p : Part K R) (n : Nat) : ∃ q, p.includes q ∧ covers n q := by
  classical
  obtain ⟨m,hm⟩ := p.bound
  let k := m+n+1
  have mk : m < k := by omega
  have nk : n < k := by omega
  let want (x : W C) := x.time = n ∧ (∃ c, R (color x) c) ∧ ¬∃ y, p.rel x y
  have choose_image : ∀ x : W C, want x → ∃ y : W C,
      R (color x) (color y) ∧ y.time = k ∧ readTag y = some x ∧
      ∀ u v, p.rel u v → (edge K x u ↔ edge K y v) := by
    rintro x ⟨time,⟨c,hc⟩,_⟩
    obtain ⟨j,hj⟩ := listed k x (time ▸ nk)
    let P (v : W C) := ∃ u, p.rel u v ∧ edge K x u
    refine ⟨born k c (.inr j) P,hc,rfl,congrArg some hj,?_⟩
    intro u v huv
    rw [born_spec K k c _ P v (Nat.lt_trans (hm _ _ huv).2 mk)]
    constructor
    · intro e
      exact ⟨(kr _ _ _ _ hc (p.good.colors huv)).mp e.1,u,huv,e⟩
    · rintro ⟨_,u',hu',e⟩
      have eq := (p.good.one hu' huv).mpr rfl
      exact eq ▸ e
  let f (x : W C) := if h : want x then Classical.choose (choose_image x h) else x
  have spec (x : W C) (h : want x) :
      R (color x) (color (f x)) ∧ (f x).time = k ∧ readTag (f x) = some x ∧
      ∀ u v, p.rel u v → (edge K x u ↔ edge K (f x) v) := by
    simpa only [f, dite_eq_left h] using Classical.choose_spec (choose_image x h)
  let U (x y : W C) := p.rel x y ∨ want x ∧ f x = y
  have uq : Match K R U := by
    constructor
    · rintro x y (h|⟨h,rfl⟩)
      · exact p.good.colors h
      · exact (spec x h).1
    · rintro x y z w (h|⟨h,rfl⟩) (l|⟨l,rfl⟩)
      · exact p.good.one h l
      · apply iff_of_false
        · intro e
          exact l.2.2 ⟨y, e ▸ h⟩
        · intro e
          have hx := (hm _ _ h).2
          rw [e,(spec z l).2.1] at hx
          omega
      · apply iff_of_false
        · intro e
          exact h.2.2 ⟨w, e.symm ▸ l⟩
        · intro e
          have hz := (hm _ _ l).2
          rw [← e,(spec x h).2.1] at hz
          omega
      · refine ⟨congrArg f,fun e => ?_⟩
        have he := congrArg readTag e
        rw [(spec x h).2.2.1,(spec z l).2.2.1] at he
        exact Option.some.inj he
    · rintro x y z w (h|⟨h,rfl⟩) (l|⟨l,rfl⟩)
      · exact p.good.adj h l
      · have e := (spec z l).2.2.2 _ _ h
        exact ⟨fun a => symm K ks (e.mp (symm K ks a)),
          fun a => symm K ks (e.mpr (symm K ks a))⟩
      · exact (spec x h).2.2.2 _ _ l
      · exact iff_of_false (same K (h.1.trans l.1.symm))
          (same K ((spec x h).2.1.trans (spec z l).2.1.symm))
  have ub : ∃ b, ∀ x y, U x y → x.time < b ∧ y.time < b := by
    refine ⟨k+1,?_⟩
    rintro x y (h|⟨h,rfl⟩)
    · obtain ⟨a,b⟩ := hm _ _ h
      omega
    · have := h.1
      have := (spec x h).2.1
      omega
  refine ⟨⟨U,uq,ub⟩,fun _ _ h => .inl h,?_⟩
  intro x hx hr
  by_cases h : ∃ y, p.rel x y
  · obtain ⟨y,hy⟩ := h
    exact ⟨y,.inl hy⟩
  · exact ⟨f x,.inr ⟨⟨hx,hr,h⟩,rfl⟩⟩


private theorem both (ks : ∀ a b, K a b → K b a)
    (kr : ∀ a b c d, R a b → R c d → (K a c ↔ K b d))
    (n : Nat) (p : Part K R) :
    ∃ q : Part K R, p.includes q ∧ covers n q ∧ covers n q.flip := by
  obtain ⟨a,ha,ca⟩ := advance ks kr p n
  obtain ⟨b,hb,cb⟩ := advance ks (fun _ _ _ _ u v => (kr _ _ _ _ u v).symm) a.flip n
  refine ⟨b.flip, fun x y h => hb y x (ha x y h),?_,cb⟩
  intro x hx hr
  obtain ⟨y,hy⟩ := ca x hx hr
  exact ⟨y,hb y x hy⟩

private theorem chain (ks : ∀ a b, K a b → K b a)
    (kr : ∀ a b c d, R a b → R c d → (K a c ↔ K b d))
    (p : Part K R) :
    ∃ s : Nat → Part K R, s 0 = p ∧
      (∀ n m, n ≤ m → (s n).includes (s m)) ∧
      (∀ n, covers n (s (n+1)) ∧ covers n (s (n+1)).flip) := by
  let s : Nat → Part K R := Nat.rec p (fun n q => Classical.choose (both ks kr n q))
  have step (n : Nat) : (s n).includes (s (n+1)) ∧
      covers n (s (n+1)) ∧ covers n (s (n+1)).flip :=
    Classical.choose_spec (both ks kr n (s n))
  refine ⟨s,rfl,?_,fun n => (step n).2⟩
  intro n m h
  induction h with
  | refl => exact fun _ _ u => u
  | step h ih => exact fun x y u => (step _).1 x y (ih x y u)

end Part

/-- Extend a finite partial isomorphism on two subpalettes. The domain
and range of R specify which colours are required. Even if R offers
multiple choices for a colour, the compatibility equivalence suffices. -/
theorem extend (ks : ∀ a b, K a b → K b a) (R : C → C → Prop)
    (kr : ∀ a b c d, R a b → R c d → (K a c ↔ K b d))
    (T : W C → W C → Prop) (t : Match K R T)
    (L : List (W C)) (small : ∀ x y, T x y → x ∈ L ∧ y ∈ L) :
    ∃ U, Match K R U ∧ (∀ x y, T x y → U x y) ∧
      (∀ x, (∃ c, R (color x) c) → ∃ y, U x y) ∧
      (∀ y, (∃ c, R c (color y)) → ∃ x, U x y) := by
  obtain ⟨n,hn⟩ := cutoff L
  let p : Part K R := ⟨T,t,⟨n,fun x y h =>
    ⟨hn x (small x y h).1, hn y (small x y h).2⟩⟩⟩
  obtain ⟨s,zero,mono,st⟩ := Part.chain ks kr p
  let U (x y : W C) := ∃ j, (s j).rel x y
  have join {x y z w} (h : U x y) (l : U z w) :
      ∃ j, (s j).rel x y ∧ (s j).rel z w := by
    obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj⟩ := l
    exact ⟨i+j,mono i _ (by omega) _ _ hi,mono j _ (by omega) _ _ hj⟩
  refine ⟨U,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · rintro x y ⟨j,h⟩
    exact (s j).good.colors h
  · intro x y z w h l
    obtain ⟨j,hj,lj⟩ := join h l
    exact (s j).good.one hj lj
  · intro x y z w h l
    obtain ⟨j,hj,lj⟩ := join h l
    exact (s j).good.adj hj lj
  · intro x y h
    exact ⟨0,zero.symm ▸ (show p.rel x y from h)⟩
  · intro x h
    obtain ⟨y,hy⟩ := (st x.time).1 x rfl h
    exact ⟨y,x.time+1,hy⟩
  · intro y h
    obtain ⟨x,hx⟩ := (st y.time).2 y rfl h
    exact ⟨x,y.time+1,hx⟩

/-- A finite match for the identity palette extends to a permutation
preserving all colours and adjacencies. -/
theorem extend_auto (ks : ∀ a b, K a b → K b a)
    (T : W C → W C → Prop) (t : Match K Eq T)
    (L : List (W C)) (small : ∀ x y, T x y → x ∈ L ∧ y ∈ L) :
    ∃ g : Auto K, ∀ x y, T x y → g.toFun x = y := by
  obtain ⟨U,m,inc,l,r⟩ := extend K ks Eq (by rintro _ _ _ _ rfl rfl; rfl) T t L small
  have dom (x : W C) : ∃ y, U x y := l x ⟨_,rfl⟩
  have cod (y : W C) : ∃ x, U x y := r y ⟨_,rfl⟩
  let f := fun x => Classical.choose (dom x)
  let h := fun y => Classical.choose (cod y)
  have hf (x) : U x (f x) := Classical.choose_spec (dom x)
  have hh (y) : U (h y) y := Classical.choose_spec (cod y)
  let g : Auto K := {
    toFun := f
    invFun := h
    left := fun x => (m.one (hh (f x)) (hf x)).mpr rfl
    right := fun y => (m.one (hf (h y)) (hh y)).mp rfl
    colors := fun x => (m.colors (hf x)).symm
    adj := fun x y => (m.adj (hf x) (hf y)).symm }
  exact ⟨g,fun x y txy => (m.one (hf x) (inc x y txy)).mp rfl⟩

theorem realize (ks : ∀ a b, K a b → K b a)
    (L : List (W C)) (f : W C → W C)
    (inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (col : ∀ x ∈ L, color (f x) = color x)
    (edges : ∀ x ∈ L, ∀ y ∈ L, edge K (f x) (f y) ↔ edge K x y) :
    ∃ g : Auto K, ∀ x ∈ L, g.toFun x = f x := by
  let T (x y : W C) := x ∈ L ∧ f x = y
  have m : Match K Eq T := by
    constructor
    · rintro x _ ⟨h,rfl⟩
      exact (col x h).symm
    · rintro x _ y _ ⟨h,rfl⟩ ⟨l,rfl⟩
      exact ⟨congrArg f,inj x h y l⟩
    · rintro x _ y _ ⟨h,rfl⟩ ⟨l,rfl⟩
      exact (edges x h y l).symm
  have small : ∀ x y, T x y → x ∈ L ++ L.map f ∧ y ∈ L ++ L.map f := by
    rintro x _ ⟨h,rfl⟩
    exact ⟨List.mem_append.mpr (.inl h),List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,h,rfl⟩))⟩
  obtain ⟨g,hg⟩ := extend_auto K ks T m _ small
  exact ⟨g,fun x hx => hg _ _ ⟨hx,rfl⟩⟩

theorem move_one (ks : ∀ a b, K a b → K b a) (L : List (W C)) (v u : W C)
    (hv : v ∉ L) (hu : u ∉ L) (e : color v = color u)
    (hp : ∀ w ∈ L, edge K v w ↔ edge K u w) :
    ∃ g : Auto K, (∀ w ∈ L, g.toFun w = w) ∧ g.toFun v = u := by
  classical
  let f := fun x => if x = v then u else x
  have fv : f v = u := ite_eq_left rfl
  have fL (x) (h : x ∈ L) : f x = x := ite_eq_right (fun a : x = v => hv (a ▸ h))
  have inj : ∀ x ∈ v::L, ∀ y ∈ v::L, f x = f y → x = y := by
    intro x hx y hy h
    rcases List.mem_cons.mp hx with rfl|a <;> rcases List.mem_cons.mp hy with rfl|b
    · rfl
    · rw [fv,fL _ b] at h
      exact False.elim (hu (h.symm ▸ b))
    · rw [fL _ a,fv] at h
      exact False.elim (hu (h ▸ a))
    · rwa [fL _ a,fL _ b] at h
  have col : ∀ x ∈ v::L, color (f x) = color x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|a
    · rw [fv,e]
    · rw [fL x a]
  have adj : ∀ x ∈ v::L, ∀ y ∈ v::L, edge K (f x) (f y) ↔ edge K x y := by
    intro x hx y hy
    rcases List.mem_cons.mp hx with rfl|a <;> rcases List.mem_cons.mp hy with rfl|b
    · exact iff_of_false (same K rfl) (same K rfl)
    · rw [fv,fL _ b]
      exact (hp _ b).symm
    · rw [fL _ a,fv]
      exact ⟨fun h => symm K ks ((hp _ a).mpr (symm K ks h)),
        fun h => symm K ks ((hp _ a).mp (symm K ks h))⟩
    · rw [fL _ a,fL _ b]
  obtain ⟨g,hg⟩ := realize K ks (v::L) f inj col adj
  exact ⟨g,fun w hw => (hg _ (List.mem_cons_of_mem _ hw)).trans (fL w hw),
    (hg _ (List.mem_cons_self ..)).trans fv⟩

end ZFF.Universal
