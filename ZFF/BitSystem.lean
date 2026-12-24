import ZFF.Fibre
import ZFF.System
import ZFF.Concrete
import ZFF.Enumerations
/-!
The graph action lifts to the bit forcing. A support fixes finitely many
graph vertices and finitely many individual row labels. The projection of
the latter to the base carrier has a common finite graph support.
-/
namespace ZFF.Force

structure Lift (a : Nat) (h : Nat → Nat) (L : Type) where
  base : Ray.G
  rows : Ray.X a h → Perm (K L)

def actionPerm (a : Nat) (h : Nat → Nat) (g : Ray.G) : Perm (Ray.X a h) where
  f := (Ray.action a h).point g
  g := (Ray.action a h).point (Ray.action a h |>.inv g)
  left := (Ray.action a h).point_left g
  right := (Ray.action a h).point_right g

namespace Lift
variable {a : Nat} {h : Nat → Nat} {L : Type}

def single (a : Nat) (h : Nat → Nat) (L : Type) : Lift a h L where
  base := Ray.g0
  rows _ := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def mul (g k : Lift a h L) : Lift a h L where
  base := (Ray.action a h).mul g.base k.base
  rows x :=
    let s := g.rows ((actionPerm a h k.base).f x)
    let t := k.rows x
    { f := s.f ∘ t.f
      g := t.g ∘ s.g
      left := fun i => by simp only [Function.comp_apply,s.left,t.left]
      right := fun i => by simp only [Function.comp_apply,t.right,s.right] }

def inv (g : Lift a h L) : Lift a h L where
  base := (Ray.action a h).inv g.base
  rows x :=
    let s := g.rows ((actionPerm a h g.base).g x)
    ⟨s.g, s.f, s.right, s.left⟩

def labels (g : Lift a h L) := labelPerm (actionPerm a h g.base) g.rows
def coords (g : Lift a h L) := coordPerm (actionPerm a h g.base) g.rows
def shift (g : Lift a h L) := isoBits (actionPerm a h g.base) g.rows

theorem labels_mul (g k : Lift a h L) (x : Label (Ray.X a h) L) :
    (g.mul k).labels.f x = g.labels.f (k.labels.f x) :=
  Prod.ext ((Ray.action a h).point_mul g.base k.base x.1) rfl

theorem coords_mul (g k : Lift a h L) (x : Coord (Ray.X a h) L) :
    (g.mul k).coords.f x = g.coords.f (k.coords.f x) :=
  Prod.ext ((Ray.action a h).point_mul g.base k.base x.1) rfl

theorem labels_inv (g : Lift a h L) (x : Label (Ray.X a h) L) :
    g.inv.labels.f x = g.labels.g x := rfl

theorem coords_inv (g : Lift a h L) (x : Coord (Ray.X a h) L) :
    g.inv.coords.f x = g.coords.g x := rfl

theorem coords_single (x : Coord (Ray.X a h) L) :
    (single a h L).coords.f x = x := by
  apply Prod.ext
  · apply Subtype.ext
    exact Graph.map_id x.1.val
  · rfl

theorem read_shift (g : Lift a h L) (p : Condition (Ray.X a h) L)
    (c : Coord (Ray.X a h) L) :
    (g.shift.f p).val (g.coords.f c) = p.val c := isoBits_val _ _ _ _

theorem shift_single (p : Condition (Ray.X a h) L) :
    (single a h L).shift.f p = p := by
  apply Condition.ext
  intro c
  have eq := read_shift (single a h L) p c
  rw [coords_single] at eq
  exact eq

theorem shift_mul (g k : Lift a h L) (p : Condition (Ray.X a h) L) :
    (g.mul k).shift.f p = g.shift.f (k.shift.f p) := by
  apply Condition.ext
  intro c
  rw [← (g.mul k).coords.right c, read_shift, coords_mul, read_shift, read_shift]

theorem shift_inv (g : Lift a h L) (p : Condition (Ray.X a h) L) :
    g.inv.shift.f p = g.shift.g p := by
  apply Condition.ext
  intro c
  obtain ⟨d, rfl⟩ : ∃ d, g.inv.coords.f d = c := ⟨_,g.inv.coords.right c⟩
  rw [read_shift, coords_inv]
  exact congrArg p.val (g.coords.right d).symm

def frequent (A : Lift a h L → Prop) : Prop :=
  ∃ (E : List Ray.Vtx) (J : List (Label (Ray.X a h) L)),
    ∀ g, (∀ w ∈ E, g.base.toFun w = w) → (∀ t ∈ J, g.labels.f t = t) → A g

theorem frequent_both {A B : Lift a h L → Prop} (s : frequent A) (t : frequent B) :
    frequent (fun g => A g ∧ B g) := by
  obtain ⟨E,J,hs⟩ := s
  obtain ⟨F,K',ht⟩ := t
  refine ⟨E ++ F,J ++ K',?_⟩
  intro g ge gj
  exact ⟨hs g (fun w hw => ge w (List.mem_append.mpr (.inl hw)))
      (fun i hi => gj i (List.mem_append.mpr (.inl hi))),
    ht g (fun w hw => ge w (List.mem_append.mpr (.inr hw)))
      (fun i hi => gj i (List.mem_append.mpr (.inr hi)))⟩

theorem frequent_conj (g : Lift a h L) {A : Lift a h L → Prop} (s : frequent A) :
    frequent (fun k => A (g.inv.mul (k.mul g))) := by
  obtain ⟨E,J,hs⟩ := s
  refine ⟨E.map g.base.toFun, J.map g.labels.f, ?_⟩
  intro k ke kj
  apply hs
  · intro w hw
    change g.base.invFun (k.base.toFun (g.base.toFun w)) = w
    rw [ke _ (List.mem_map.mpr ⟨w,hw,rfl⟩),g.base.left]
  · intro t ht
    rw [labels_mul, labels_mul, labels_inv, kj _ (List.mem_map.mpr ⟨t,ht,rfl⟩), g.labels.left]

end Lift

def bits (a : Nat) (h : Nat → Nat) (L : Type) : System (Condition (Ray.X a h) L) where
  G := Lift a h L
  shift := Lift.shift
  unit := Lift.single a h L
  mul := Lift.mul
  inv := Lift.inv
  shift_unit := Lift.shift_single
  shift_mul := Lift.shift_mul
  shift_inv := Lift.shift_inv
  often := Lift.frequent
  full := ⟨[],[],fun _ _ _ => True.intro⟩
  upward := by
    rintro _ _ ⟨E,J,hs⟩ k
    exact ⟨E,J,fun g w i => k g (hs g w i)⟩
  both := Lift.frequent_both
  conj := Lift.frequent_conj

end ZFF.Force

namespace ZFF.Force
variable {a : Nat} {h : Nat → Nat} {L : Type}

/-- Project finitely many labels to the graph and collect their supports. -/
theorem label_supports (J : List (Label (Ray.X a h) L)) :
    ∃ F : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ F, g.toFun w = w) →
      ∀ t ∈ J, (actionPerm a h g).f t.1 = t.1 := by
  induction J with
  | nil => exact ⟨[], fun _ _ _ ht => False.elim (List.not_mem_nil ht)⟩
  | cons t J ih =>
    obtain ⟨F,hF⟩ := ih
    obtain ⟨E,hE,_⟩ := Ray.cover a h t.1
    refine ⟨E ++ F, ?_⟩
    intro g hg s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hE g (fun w hw => hg w (List.mem_append.mpr (.inl hw)))
    · exact hF g (fun w hw => hg w (List.mem_append.mpr (.inr hw))) s hs

/-- A common extension implementing a prescribed base movement while
respecting a finite support of names and individual row labels. -/
theorem lift_common (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (p : Condition (Ray.X a h) L) {A : Lift a h L → Prop} (hA : (bits a h L).often A) :
    ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) →
      ∃ s : Lift a h L, s.base = g ∧ A s ∧ ∃ r, r ≤ p ∧ r ≤ s.shift.f p := by
  obtain ⟨E,J,he⟩ := hA
  obtain ⟨F,hF⟩ := label_supports J
  refine ⟨E ++ F, ?_⟩
  intro g hg
  obtain ⟨σ, fixed, r, rp, rs⟩ := displace_common pair inj nat ni p (actionPerm a h g)
  refine ⟨⟨g,σ⟩, rfl, he _ (fun w hw => hg w (List.mem_append.mpr (.inl hw))) ?_, r, rp, rs⟩
  intro t ht
  have hx := hF g (fun w hw => hg w (List.mem_append.mpr (.inr hw))) t ht
  exact Prod.ext hx (fixed t.1 hx t.2)

end ZFF.Force

namespace ZFF.Force

theorem displaceSupport (a : Nat) (h : Nat → Nat) (L : Type)
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (q : Condition (Ray.X a h) L) (D : Lift a h L → Prop) (ho : (bits a h L).often D) :
    ∃ E : List Ray.Vtx, ∀ g : Ray.G, (∀ w ∈ E, g.toFun w = w) →
      ∃ j : Lift a h L, j.base = g ∧ D j ∧ ∃ r, r ≤ q ∧ r ≤ ((bits a h L).shift j).f q :=
  lift_common pair inj nat ni q ho

theorem basicOften (a : Nat) (h : Nat → Nat) (L : Type) (E : List Ray.Vtx) :
    (bits a h L).often (fun j => ∀ w ∈ E, j.base.toFun w = w) :=
  ⟨E, [], fun _ he _ => he⟩

end ZFF.Force
