import ZFF.Palette
import ZFF.UniversalGraph
import ZFF.Local

/-!
# The action on finite records in the coloured graph

A colour-preserving graph automorphism acts on every name in a record.
The tag stays fixed. All vertices occurring in the names give a finite
support. The graph's fresh points also compute the exact region required
for one supported power set.
-/

namespace ZFF.Ray
open Graph
abbrev Vtx := Universal.W Color
abbrev G := Universal.Auto allow

def region (h : Nat → Nat) (v : Vtx) : Prop :=
  h (ray (Universal.color v)) ≤ level (Universal.color v)

abbrev X (a : Nat) (h : Nat → Nat) :=
  {r : Graph.Record Vtx (I a) // Graph.ValidRecord (region h) r}

theorem allow_symm (a b : Color) (e : allow a b) : allow b a :=
  ⟨e.1.symm, e.2.symm⟩

theorem allow_irrefl (a : Color) : ¬ allow a a := by
  rintro ⟨_, h⟩
  omega

def g0 : G where
  toFun := id
  invFun := id
  left _ := rfl
  right _ := rfl
  colors _ := rfl
  adj _ _ := Iff.rfl

theorem stable (h : Nat → Nat) (g : G) (v : Vtx) (hv : region h v) :
    region h (g.toFun v) := by
  unfold region
  rw [g.colors]
  exact hv

def action (a : Nat) (h : Nat → Nat) :
    Graph.FreshAction G Vtx (X a h) Color where
  vertex g := g.toFun
  point g := Graph.actRecord g.toFun (region h) (stable h g)
  mul := Universal.Auto.mul
  inv := Universal.Auto.inv
  vertex_mul _ _ _ := rfl
  point_mul g k x := by
    apply Subtype.ext
    exact (Graph.map_map x.val k.toFun g.toFun).symm
  vertex_left g v := g.left v
  point_right g x := by
    apply Subtype.ext
    change (x.val.map g.invFun).map g.toFun = x.val
    rw [Graph.map_map, show g.toFun ∘ g.invFun = id from funext g.right,
      Graph.map_id]
  color := Universal.color
  edge := Universal.edge allow
  color_map g := g.colors
  edge_map g := g.adj
  independent x y col e := by
    have he := Universal.edge_ok allow e
    rw [col] at he
    exact allow_irrefl _ he
  fresh := Universal.fresh_copy allow allow_symm
  extend := Universal.move_one allow allow_symm

theorem cover (a : Nat) (h : Nat → Nat) :
    (action a h).coveredBy (region h) := by
  intro x
  obtain ⟨L, hL, hv⟩ := Graph.vertices x
  refine ⟨L, ?_, hL⟩
  intro g hg
  apply Subtype.ext
  change x.val.map g.toFun = x.val
  rw [Graph.map_same hv (f := g.toFun) (g := id) hg, Graph.map_id]

theorem region_expanded (a : Nat) (h : Nat → Nat) :
    (action a h).expanded (region h) = region (fun i => h i - 1) := by
  funext v
  apply propext
  change (region h v ∨ ∃ w, region h w ∧ Universal.edge allow v w) ↔
    h (ray (Universal.color v)) - 1 ≤ level (Universal.color v)
  constructor
  · rintro (hv | ⟨w, hw, e⟩)
    · unfold region at hv
      omega
    · obtain ⟨hr, hl⟩ := Universal.edge_ok allow e
      unfold region at hw
      rw [hr]
      omega
  · intro hv
    let c := Color.high (ray (Universal.color v)) (level (Universal.color v))
    obtain ⟨w, hw, _, he⟩ := Universal.fresh allow allow_symm c [v] (fun _ => True)
    refine .inr ⟨w, ?_, ?_⟩
    · unfold region
      rw [hw]
      change h (ray (Universal.color v)) ≤ level (Universal.color v) + 1
      omega
    · have e := (he v (List.mem_singleton.mpr rfl)).mpr ⟨⟨rfl, .inl rfl⟩, True.intro⟩
      exact Universal.symm allow allow_symm e

/-- Any partial isomorphism whose domain is a finite list extends.
Only values of the supplied map on that list are relevant. -/
theorem realize (L : List Vtx) (f : Vtx → Vtx)
    (inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y)
    (col : ∀ x ∈ L, Universal.color (f x) = Universal.color x)
    (edges : ∀ x ∈ L, ∀ y ∈ L, Universal.edge allow (f x) (f y) ↔
      Universal.edge allow x y) :
    ∃ g : G, ∀ x ∈ L, g.toFun x = f x :=
  Universal.realize allow allow_symm L f inj col edges

end ZFF.Ray
