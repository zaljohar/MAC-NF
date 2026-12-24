import ZFF.Records
import ZFF.SupportIntersection

namespace ZFF.Graph
universe u v
variable {W : Type u} {I : Type v} {U V : W → Prop}

abbrev Family (I : Type v) (U : W → Prop) := {r : Record W I // ValidRecord U r}

theorem map_map (a : Record W I) (f g : W → W) :
    (a.map f).map g = a.map (g ∘ f) := by
  refine Record.ext ?_ ?_
  · rfl
  intro e
  constructor
  · rintro ⟨l,⟨k,hk,rfl⟩,rfl⟩
    exact ⟨k,hk,(List.map_map).symm⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨_,⟨l,hl,rfl⟩,List.map_map⟩

theorem map_same {a : Record W I} (ha : ValidRecord U a) {f g : W → W}
    (he : ∀ w, U w → f w = g w) : a.map f = a.map g := by
  refine Record.ext ?_ ?_
  · rfl
  intro e
  have k (l : List W) (h : a.names l) : l.map f = l.map g :=
    List.map_congr_left (fun w hw => he w (ha l h w hw))
  exact ⟨fun ⟨l,hl,h⟩ => ⟨l,hl,(k l hl).symm.trans h⟩,
         fun ⟨l,hl,h⟩ => ⟨l,hl,(k l hl).trans h⟩⟩

theorem map_id (a : Record W I) : a.map id = a := by
  refine Record.ext ?_ ?_
  · rfl
  intro e
  change (∃ l, a.names l ∧ l.map id = e) ↔ _
  simp

def remap (I : Type v) (U V : W → Prop) (f : W → W)
    (hf : ∀ w, U w → V (f w)) (a : Family I U) : Family I V := by
  refine ⟨a.val.map f, ?_⟩
  rintro e ⟨l,hl,rfl⟩ w hw
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
  exact hf x (a.property l hl x hx)

theorem remap_inv (f g : W → W)
    (hf : ∀ w, U w → V (f w)) (hg : ∀ w, V w → U (g w))
    (inv : ∀ w, U w → g (f w) = w) (a : Family I U) :
    remap I V U g hg (remap I U V f hf a) = a := by
  apply Subtype.ext
  change (a.val.map f).map g = a.val
  rw [map_map, map_same a.property (f:=g ∘ f) (g:=id) inv, map_id]

theorem vertices (a : Family I U) :
    ∃ l : List W, (∀ w ∈ l, U w) ∧ ValidRecord (fun w => w ∈ l) a.val := by
  classical
  obtain ⟨L,h⟩ := a.val.finite
  refine ⟨L.flatten.filter (fun w => decide (U w)), ?_, ?_⟩
  · intro w hw
    exact of_decide_eq_true (List.mem_filter.mp hw).2
  · intro e he w hw
    exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨e,h e he,hw⟩,
      decide_eq_true (a.property e he w hw)⟩

/-- Lift a finite conjugacy test on vertices to any two records. -/
theorem remap_two (I : Type v) {G : Type u} (v : G → W → W)
    (su : ∀ g w, U w → U (v g w)) (sv : ∀ g w, V w → V (v g w))
    (f : W → W) (hf : ∀ w, U w → V (f w))
    (L : ∀ E : List W, ∃ D : List W, ∀ g : G, (∀ w ∈ D, v g w = w) →
      ∀ t : List W, (∀ w ∈ t, U w) → ∃ h : G, (∀ w ∈ E, v h w = w) ∧
        ∀ w ∈ t, f (v h w) = v g (f w))
    (E : List W) :
    ∃ D : List W, ∀ g : G, (∀ w ∈ D, v g w = w) → ∀ x y : Family I U,
      ∃ h : G, (∀ w ∈ E, v h w = w) ∧
        remap I U V f hf (actRecord (v h) U (su h) x) =
          actRecord (v g) V (sv g) (remap I U V f hf x) ∧
        remap I U V f hf (actRecord (v h) U (su h) y) =
          actRecord (v g) V (sv g) (remap I U V f hf y) := by
  obtain ⟨D,hD⟩ := L E
  refine ⟨D,fun g hg x y => ?_⟩
  obtain ⟨l,hl,el⟩ := vertices x
  obtain ⟨k,hk,ek⟩ := vertices y
  obtain ⟨h,fix,act⟩ := hD g hg (l++k) (fun w hw =>
    (List.mem_append.mp hw).elim (hl w) (hk w))
  refine ⟨h,fix,?_,?_⟩
  · apply Subtype.ext
    change (x.val.map (v h)).map f = (x.val.map f).map (v g)
    rw [map_map,map_map]
    exact map_same el fun w hw => act w (List.mem_append.mpr (.inl hw))
  · apply Subtype.ext
    change (y.val.map (v h)).map f = (y.val.map f).map (v g)
    rw [map_map,map_map]
    exact map_same ek fun w hw => act w (List.mem_append.mpr (.inr hw))

end ZFF.Graph
