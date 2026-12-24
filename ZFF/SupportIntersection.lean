import Std

/-!
Finite supports for graph actions.

The hypotheses use one-point homogeneity, fresh duplicates and the absence
of edges between vertices of the same colour. Supports are lists whose order
and repetitions are ignored. The point action can be on any carrier X.
-/
namespace ZFF.Graph

universe u v w z

structure FreshAction (G : Type u) (W : Type v) (X : Type w) (C : Type z) where
  vertex : G → W → W
  point : G → X → X
  mul : G → G → G
  inv : G → G
  vertex_mul : ∀ g h x, vertex (mul g h) x = vertex g (vertex h x)
  point_mul : ∀ g h x, point (mul g h) x = point g (point h x)
  vertex_left : ∀ g x, vertex (inv g) (vertex g x) = x
  point_right : ∀ g x, point g (point (inv g) x) = x
  color : W → C
  edge : W → W → Prop
  color_map : ∀ g x, color (vertex g x) = color x
  edge_map : ∀ g x y, edge (vertex g x) (vertex g y) ↔ edge x y
  independent : ∀ x y, color x = color y → ¬ edge x y
  fresh : ∀ (L : List W) v, ∃ u, u ≠ v ∧ u ∉ L ∧ color u = color v ∧
    ∀ w ∈ L, edge u w ↔ edge v w
  extend : ∀ (L : List W) v u, v ∉ L → u ∉ L → color v = color u →
    (∀ w ∈ L, edge v w ↔ edge u w) →
    ∃ g, (∀ w ∈ L, vertex g w = w) ∧ vertex g v = u

namespace FreshAction

variable {G : Type u} {W : Type v} {X : Type w} {C : Type z}
variable (P : FreshAction G W X C)

noncomputable def eraseVertex (E : List W) (v : W) : List W := by
  classical
  exact E.filter (fun w => decide (w ≠ v))

theorem mem_eraseVertex (E : List W) (v w : W) :
    w ∈ eraseVertex E v ↔ w ∈ E ∧ w ≠ v := by
  classical
  simp [eraseVertex]

theorem erase_shorter (E : List W) (v : W) (hv : v ∈ E) :
    (eraseVertex E v).length < E.length := by
  classical
  have sub : (eraseVertex E v).Sublist E := List.filter_sublist
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro heq
  have he := sub.eq_of_length heq
  have h : v ∈ eraseVertex E v := by rw [he]; exact hv
  exact ((mem_eraseVertex E v v).mp h).2 rfl

def fixes (g : G) (E : List W) : Prop := ∀ w ∈ E, P.vertex g w = w

def stabilizes (Y : X → Prop) (g : G) : Prop := ∀ x, Y (P.point g x) ↔ Y x

def supports (Y : X → Prop) (E : List W) : Prop :=
  ∀ g, P.fixes g E → P.stabilizes Y g

def least (Y : X → Prop) (E : List W) : Prop :=
  P.supports Y E ∧ ∀ D, P.supports Y D → ∀ v ∈ E, v ∈ D

def supportsPoint (x : X) (T : List W) : Prop := ∀ g, P.fixes g T → P.point g x = x

theorem vertex_inj (g : G) {a b : W} (h : P.vertex g a = P.vertex g b) : a = b := by
  have he := congrArg (P.vertex (P.inv g)) h
  rw [P.vertex_left, P.vertex_left] at he
  exact he

theorem stabilizes_mul {Y : X → Prop} {g h : G}
    (hg : P.stabilizes Y g) (hh : P.stabilizes Y h) :
    P.stabilizes Y (P.mul g h) := by
  intro x
  rw [P.point_mul]
  exact (hg (P.point h x)).trans (hh x)

theorem residual_fixes {g h : G} {E : List W}
    (eq : ∀ w ∈ E, P.vertex g w = P.vertex h w) :
    P.fixes (P.mul (P.inv h) g) E := by
  intro w hw
  rw [P.vertex_mul, eq w hw, P.vertex_left]

theorem transfer {Y : X → Prop} {E : List W} {g h : G} (s : P.supports Y E)
    (hh : P.stabilizes Y h) (eq : ∀ w ∈ E, P.vertex g w = P.vertex h w) :
    P.stabilizes Y g := by
  have hr := s _ (P.residual_fixes eq)
  intro x
  have h' := P.stabilizes_mul hh hr x
  rw [P.point_mul, P.point_mul, P.point_right] at h'
  exact h'

theorem point_agree {x : X} {T : List W} {g h : G} (s : P.supportsPoint x T)
    (eq : ∀ w ∈ T, P.vertex g w = P.vertex h w) :
    P.point g x = P.point h x := by
  have h' := congrArg (P.point h) (s _ (P.residual_fixes eq))
  rw [P.point_mul, P.point_right] at h'
  exact h'

theorem moved_outside {g : G} {E : List W} {v : W}
    (fg : P.fixes g (eraseVertex E v)) (neq : P.vertex g v ≠ v) :
    P.vertex g v ∉ E := by
  intro hin
  exact neq (P.vertex_inj g (fg _ ((mem_eraseVertex E v _).mpr ⟨hin, neq⟩)))

/-- A translate of v has the same incidence on E as v itself. At v the two
edges are absent because the vertices have the same colour. -/
theorem moved_profile {g : G} {E : List W} {v : W}
    (fg : P.fixes g (eraseVertex E v)) :
    ∀ w ∈ E, P.edge (P.vertex g v) w ↔ P.edge v w := by
  intro w hw
  by_cases he : w = v
  · subst w
    exact iff_of_false (P.independent _ _ (P.color_map g v)) (P.independent v v rfl)
  · have pat := P.edge_map g v w
    rw [fg w ((mem_eraseVertex E v w).mpr ⟨hw, he⟩)] at pat
    exact pat

/-- A vertex omitted by any other support can be removed. -/
theorem delete_of_second {Y : X → Prop} {E D : List W} {v : W}
    (sE : P.supports Y E) (sD : P.supports Y D) (hd : v ∉ D) :
    P.supports Y (eraseVertex E v) := by
  intro g fg
  by_cases eq : P.vertex g v = v
  · apply sE g
    intro w hw
    by_cases h : w = v
    · rw [h]; exact eq
    · exact fg w ((mem_eraseVertex E v w).mpr ⟨hw, h⟩)
  let L := eraseVertex E v ++ D
  have hv : v ∉ L := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact ((mem_eraseVertex E v v).mp h).2 rfl
    · exact hd h
  obtain ⟨u, neq, hu, col, edges⟩ := P.fresh L v
  obtain ⟨h, fh, ah⟩ := P.extend L v u hv hu col.symm (fun w hw => (edges w hw).symm)
  have fhE : P.fixes h (eraseVertex E v) := fun w hw => fh w (List.mem_append.mpr (.inl hw))
  have fhD : P.fixes h D := fun w hw => fh w (List.mem_append.mpr (.inr hw))
  have moved : P.vertex h v ≠ v := by rw [ah]; exact neq
  obtain ⟨k, fk, ak⟩ := P.extend E (P.vertex h v) (P.vertex g v)
    (P.moved_outside fhE moved) (P.moved_outside fg eq)
    ((P.color_map h v).trans (P.color_map g v).symm)
    (fun w hw => (P.moved_profile fhE w hw).trans (P.moved_profile fg w hw).symm)
  apply P.transfer sE (P.stabilizes_mul (sE k fk) (sD h fhD))
  intro w hw
  rw [P.vertex_mul]
  by_cases hvw : w = v
  · subst w; exact ak.symm
  · have mem := (mem_eraseVertex E v w).mpr ⟨hw, hvw⟩
    rw [fg w mem, fhE w mem, fk w hw]

/-- Descent on the number of entries produces a least support by inclusion. -/
theorem exists_least {Y : X → Prop} {E : List W} (sE : P.supports Y E) :
    ∃ F, P.least Y F := by
  classical
  suffices aux : ∀ n (A : List W), A.length = n → P.supports Y A → ∃ F, P.least Y F from
    aux E.length E rfl sE
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A ha sa
    by_cases h : ∀ D, P.supports Y D → ∀ v ∈ A, v ∈ D
    · exact ⟨A, sa, h⟩
    obtain ⟨D, hD⟩ := Classical.not_forall.mp h
    obtain ⟨sd, missing⟩ := Classical.not_imp.mp hD
    obtain ⟨v, hv⟩ := Classical.not_forall.mp missing
    obtain ⟨va, vd⟩ := Classical.not_imp.mp hv
    have short := erase_shorter A v va
    rw [ha] at short
    exact ih _ short _ rfl (P.delete_of_second sa sd vd)

/-- Intersections are interpreted extensionally, with arbitrary list order. -/
theorem intersect {Y : X → Prop} {E D L : List W} (sE : P.supports Y E)
    (sD : P.supports Y D) (hl : ∀ w, w ∈ L ↔ w ∈ E ∧ w ∈ D) : P.supports Y L := by
  obtain ⟨F, sf, sub⟩ := P.exists_least sE
  intro g fg
  exact sf g (fun w hw => fg w ((hl w).mpr ⟨sub E sE w hw, sub D sD w hw⟩))

/-- A point of the carrier has support inside V. -/
def coveredBy (V : W → Prop) : Prop :=
  ∀ x, ∃ T, P.supportsPoint x T ∧ ∀ w ∈ T, V w

/-- The closed one-step neighbourhood of V. -/
def expanded (V : W → Prop) (v : W) : Prop := V v ∨ ∃ w, V w ∧ P.edge v w

/-- A vertex beyond the one-step neighbourhood is redundant. For a given
point x, correct the image of v while fixing the translated support of x. -/
theorem delete_outside {Y : X → Prop} {E : List W} {v : W} {V : W → Prop}
    (sE : P.supports Y E) (cover : P.coveredBy V)
    (stable : ∀ g w, V w → V (P.vertex g w)) (far : ¬ P.expanded V v) :
    P.supports Y (eraseVertex E v) := by
  intro g fg x
  obtain ⟨T, sx, tV⟩ := cover x
  let L := eraseVertex E v ++ T.map (P.vertex g)
  have vv : ¬ V v := fun h => far (.inl h)
  have remote : ∀ w, V w → ¬ P.edge v w := fun w hw e => far (.inr ⟨w, hw, e⟩)
  have avoid : v ∉ L := by
    intro hv
    rcases List.mem_append.mp hv with h | h
    · exact ((mem_eraseVertex E v v).mp h).2 rfl
    · obtain ⟨w, hw, he⟩ := List.mem_map.mp h
      exact vv (he ▸ stable g w (tV w hw))
  have avoid' : P.vertex g v ∉ L := by
    intro hv
    rcases List.mem_append.mp hv with h | h
    · have eq := P.vertex_inj g (fg _ h)
      exact ((mem_eraseVertex E v _).mp h).2 eq
    · obtain ⟨w, hw, he⟩ := List.mem_map.mp h
      exact vv (P.vertex_inj g he ▸ tV w hw)
  have pat : ∀ w ∈ L, P.edge (P.vertex g v) w ↔ P.edge v w := by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact P.moved_profile fg w ((mem_eraseVertex E v w).mp h).1
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
      exact iff_of_false (fun e => remote r (tV r hr) ((P.edge_map g v r).mp e))
        (remote _ (stable g r (tV r hr)))
  obtain ⟨k, fk, ak⟩ := P.extend L (P.vertex g v) v avoid' avoid (P.color_map g v) pat
  have fixesE : P.fixes (P.mul k g) E := by
    intro w hw
    rw [P.vertex_mul]
    by_cases eq : w = v
    · subst w; exact ak
    · have h := (mem_eraseVertex E v w).mpr ⟨hw, eq⟩
      rw [fg w h]
      exact fk w (List.mem_append.mpr (.inl h))
  have same : P.point g x = P.point (P.mul k g) x := by
    apply P.point_agree sx
    intro w hw
    rw [P.vertex_mul]
    exact (fk _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨w, hw, rfl⟩)))).symm
  rw [same]
  exact sE _ fixesE x

theorem least_local {Y : X → Prop} {E : List W} {V : W → Prop}
    (s : P.least Y E) (cover : P.coveredBy V)
    (stable : ∀ g w, V w → V (P.vertex g w)) :
    ∀ v ∈ E, P.expanded V v := by
  intro v hv
  apply Classical.byContradiction
  intro far
  have ht := s.2 _ (P.delete_outside s.1 cover stable far) v hv
  exact ((mem_eraseVertex E v v).mp ht).2 rfl

end FreshAction
end ZFF.Graph
