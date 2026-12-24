import ZFF.Types
import ZFF.Enumerations
import ZFF.Local

/-!
Incidence frames whose graph codes are all finitely supported symmetric
relations. A point bijection can transport frames using different actions.
For each finite support and pair of points it suffices to match motions
on that pair, with a support bound independent of the pair.
-/

namespace ZFF.Graph
universe u v w z s t c

variable {G : Type u} {W : Type v} {X : Type w} {H : Type z} {V : Type s} {Y : Type t}

/-- Loops are allowed. No global choice of one support for each graph is needed. -/
def SupportedGraph (v : G → W → W) (act : G → X → X) (R : X → X → Prop) : Prop :=
  (∀ x y, R x y ↔ R y x) ∧
  ∃ E : List W, ∀ g, (∀ w ∈ E, v g w = w) → ∀ x y, R (act g x) (act g y) ↔ R x y

def supportedFrame (v : G → W → W) (act : G → X → X) : EF.Frame.{w,w} where
  Point := X
  Graph := {R : X → X → Prop // SupportedGraph v act R}
  edge R := R.val

/-- For each source support choose a target support. Each target motion
fixing the latter must be realizable on the two indicated points. -/
def ForwardLocal (v : G → W → W) (act : G → X → X) (v' : H → V → V)
    (act' : H → Y → Y) (f : X → Y) : Prop :=
  ∀ E : List W, ∃ D : List V, ∀ g : H, (∀ w ∈ D, v' g w = w) →
    ∀ x y : X, ∃ h : G, (∀ w ∈ E, v h w = w) ∧
      f (act h x) = act' g (f x) ∧ f (act h y) = act' g (f y)

/-- The reverse condition, still expressed on the two source points. -/
def BackwardLocal (v : G → W → W) (act : G → X → X) (v' : H → V → V)
    (act' : H → Y → Y) (f : X → Y) : Prop :=
  ∀ D : List V, ∃ E : List W, ∀ h : G, (∀ w ∈ E, v h w = w) →
    ∀ x y : X, ∃ g : H, (∀ w ∈ D, v' g w = w) ∧
      f (act h x) = act' g (f x) ∧ f (act h y) = act' g (f y)

def supportLocalTransport (v : G → W → W) (act : G → X → X) (v' : H → V → V)
    (act' : H → Y → Y) (f : X → Y) (inj : Function.Injective f)
    (onto : Function.Surjective f) (forth : ForwardLocal v act v' act' f)
    (back : BackwardLocal v act v' act' f) :
    EF.Transport (supportedFrame v act) (supportedFrame v' act') where
  f := f
  inject := inj
  onto := onto
  forward R := by
    let Q : Y → Y → Prop := fun a b => ∃ x y, f x = a ∧ f y = b ∧ R.val x y
    have matchQ (x y : X) : R.val x y ↔ Q (f x) (f y) := by
      constructor
      · exact fun hr => ⟨x, y, rfl, rfl, hr⟩
      · rintro ⟨a,b,hx,hy,h⟩
        rwa [← inj hx, ← inj hy]
    have supported : SupportedGraph v' act' Q := by
      obtain ⟨symR, E, fixed⟩ := R.property
      obtain ⟨D, move⟩ := forth E
      constructor
      · intro a b
        obtain ⟨x,rfl⟩ := onto a
        obtain ⟨y,rfl⟩ := onto b
        exact (matchQ x y).symm.trans ((symR x y).trans (matchQ y x))
      · refine ⟨D, ?_⟩
        intro g hg a b
        obtain ⟨x,rfl⟩ := onto a
        obtain ⟨y,rfl⟩ := onto b
        obtain ⟨h,hh,hx,hy⟩ := move g hg x y
        rw [← hx, ← hy, ← matchQ, ← matchQ]
        exact fixed h hh x y
    exact ⟨⟨Q,supported⟩,matchQ⟩
  backward Q := by
    let R : X → X → Prop := fun x y => Q.val (f x) (f y)
    have supported : SupportedGraph v act R := by
      obtain ⟨symQ,D,fixed⟩ := Q.property
      obtain ⟨E,move⟩ := back D
      refine ⟨fun x y => symQ (f x) (f y), E, ?_⟩
      intro h hh x y
      obtain ⟨g,hg,hx,hy⟩ := move h hh x y
      unfold R
      rw [hx,hy]
      exact fixed g hg (f x) (f y)
    exact ⟨⟨R,supported⟩,fun _ _ => Iff.rfl⟩

/-- A single equivariance identity suffices when the vertex action is shared. -/
def supportTransport (v : G → W → W) (act : G → X → X) (act' : G → Y → Y)
    (f : X → Y) (inj : Function.Injective f) (onto : Function.Surjective f)
    (equiv : ∀ g x, f (act g x) = act' g (f x)) :
    EF.Transport (supportedFrame v act) (supportedFrame v act') :=
  supportLocalTransport v act v act' f inj onto
    (fun E => ⟨E, fun g hg x y => ⟨g,hg,equiv g x,equiv g y⟩⟩)
    (fun D => ⟨D, fun h hh x y => ⟨h,hh,equiv h x,equiv h y⟩⟩)

variable {C : Type c}
namespace FreshAction

variable (A : FreshAction G W X C)

/-- Keep the vertex action and replace the points by ordered pairs. -/
def paired : FreshAction G W (X × X) C where
  vertex := A.vertex
  point g xy := (A.point g xy.1, A.point g xy.2)
  mul := A.mul
  inv := A.inv
  vertex_mul := A.vertex_mul
  point_mul _ _ _ := Prod.ext (A.point_mul _ _ _) (A.point_mul _ _ _)
  vertex_left := A.vertex_left
  point_right _ _ := Prod.ext (A.point_right _ _) (A.point_right _ _)
  color := A.color
  edge := A.edge
  color_map := A.color_map
  edge_map := A.edge_map
  independent := A.independent
  fresh := A.fresh
  extend := A.extend

theorem pair_coverage {U : W → Prop} (ha : A.coveredBy U) : A.paired.coveredBy U := by
  rintro ⟨x,y⟩
  obtain ⟨E,hx,he⟩ := ha x
  obtain ⟨D,hy,hd⟩ := ha y
  refine ⟨E++D, fun g h => ?_, fun w hw => (List.mem_append.mp hw).elim (he w) (hd w)⟩
  exact Prod.ext (hx g (fun w hw => h w (List.mem_append.mpr (.inl hw))))
    (hy g (fun w hw => h w (List.mem_append.mpr (.inr hw))))

/-- Every supported graph admits a support in the closed one-step
neighbourhood of the vertices used for its two endpoints. -/
theorem graph_local {U : W → Prop} (cover : A.coveredBy U)
    (stable : ∀ g w, U w → U (A.vertex g w)) {R : X → X → Prop}
    (hr : SupportedGraph A.vertex A.point R) :
    ∃ L : List W, (∀ w ∈ L, A.expanded U w) ∧
      ∀ g, A.fixes g L → ∀ x y, R (A.point g x) (A.point g y) ↔ R x y := by
  obtain ⟨_,E,he⟩ := hr
  have h : A.paired.supports (fun xy => R xy.1 xy.2) E :=
    fun g fg xy => he g fg xy.1 xy.2
  obtain ⟨L,hl⟩ := A.paired.exists_least h
  exact ⟨L,A.paired.least_local hl (A.pair_coverage cover) stable,
    fun g fg x y => hl.1 g fg (x,y)⟩

end FreshAction

/-- Vertex-level test with the support constrained to the one-step expansion. -/
def VertexTest (A : FreshAction G W X C) (U : W → Prop) (f : W → W) : Prop :=
  ∀ E : List W, (∀ w ∈ E, A.expanded U w) →
    ∃ D : List W, ∀ g : G, (∀ w ∈ D, A.vertex g w = w) →
    ∀ t : List W, (∀ w ∈ t, U w) → ∃ h : G, (∀ w ∈ E, A.vertex h w = w) ∧
      ∀ w ∈ t, f (A.vertex h w) = A.vertex g (f w)

/-- Lift the restricted test to arbitrary support lists by correcting
one vertex outside the expansion at a time. The correction fixes the images
of the whole test list simultaneously. -/
theorem unrestrictedTest (A : FreshAction G W X C) (U : W → Prop)
    (su : ∀ g w, U w → U (A.vertex g w)) (f : W → W) (hf : VertexTest A U f) :
    ∀ E : List W, ∃ D : List W, ∀ g : G, (∀ w ∈ D, A.vertex g w = w) →
      ∀ t : List W, (∀ w ∈ t, U w) → ∃ h : G, (∀ w ∈ E, A.vertex h w = w) ∧
        ∀ w ∈ t, f (A.vertex h w) = A.vertex g (f w) := by
  intro E
  generalize he : E.length = n
  induction n using Nat.strongRecOn generalizing E with
  | ind n ih =>
    by_cases h : ∀ w ∈ E, A.expanded U w
    · exact hf E h
    obtain ⟨v,hv⟩ := Classical.not_forall.mp h
    obtain ⟨hve,far⟩ := Classical.not_imp.mp hv
    let F := FreshAction.eraseVertex E v
    have hshort : F.length < n := by rw [← he]; exact FreshAction.erase_shorter E v hve
    obtain ⟨D,hD⟩ := ih _ hshort F rfl
    refine ⟨D, ?_⟩
    intro g hg t ht
    obtain ⟨k,fk,eq⟩ := hD g hg t ht
    by_cases fixed : A.vertex k v = v
    · refine ⟨k, ?_, eq⟩
      intro w hw
      by_cases e : w = v
      · exact e.symm ▸ fixed
      · exact fk w ((FreshAction.mem_eraseVertex E v w).mpr ⟨hw,e⟩)
    have nmem : ¬U v := fun hv => far (.inl hv)
    have remote : ∀ w, U w → ¬A.edge v w := fun w hw e => far (.inr ⟨w,hw,e⟩)
    let L := F ++ t.map (A.vertex k)
    have avoid : v ∉ L := by
      intro hin
      rcases List.mem_append.mp hin with ha | ha
      · exact ((FreshAction.mem_eraseVertex E v _).mp ha).2 rfl
      · obtain ⟨w,hw,e⟩ := List.mem_map.mp ha
        exact nmem (e ▸ su k w (ht w hw))
    have avoid' : A.vertex k v ∉ L := by
      intro hin
      rcases List.mem_append.mp hin with ha | ha
      · exact A.moved_outside (E:=E) (v:=v) (g:=k) fk fixed
          ((FreshAction.mem_eraseVertex E v _).mp ha).1
      · obtain ⟨w,hw,e⟩ := List.mem_map.mp ha
        exact nmem (A.vertex_inj k e ▸ ht w hw)
    have pat : ∀ w ∈ L, A.edge (A.vertex k v) w ↔ A.edge v w := by
      intro w hw
      rcases List.mem_append.mp hw with ha | ha
      · exact A.moved_profile (E:=E) (v:=v) (g:=k) fk w
          ((FreshAction.mem_eraseVertex E v w).mp ha).1
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
        exact iff_of_false (fun e => remote r (ht r hr) ((A.edge_map k v r).mp e))
          (remote _ (su k r (ht r hr)))
    obtain ⟨m,fm,hm⟩ := A.extend L (A.vertex k v) v avoid' avoid (A.color_map k v) pat
    refine ⟨A.mul m k, ?_, ?_⟩
    · intro w hw
      rw [A.vertex_mul]
      by_cases e : w = v
      · subst w; exact hm
      · have hw' := (FreshAction.mem_eraseVertex E v w).mpr ⟨hw,e⟩
        rw [fk w hw']
        exact fm w (List.mem_append.mpr (.inl hw'))
    · intro w hw
      rw [A.vertex_mul,fm _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨w,hw,rfl⟩)))]
      exact eq w hw

section RecordTransport

variable {G W : Type u} {X : Type w} {C : Type c}

theorem recordForward (I : Type v) (A : FreshAction G W X C) (U V : W → Prop)
    (su : ∀ g w, U w → U (A.vertex g w)) (sv : ∀ g w, V w → V (A.vertex g w))
    (f : W → W) (hf : ∀ w, U w → V (f w)) (forth : VertexTest A U f) :
    ForwardLocal A.vertex (fun a => actRecord (I:=I) (A.vertex a) U (su a))
      A.vertex (fun a => actRecord (I:=I) (A.vertex a) V (sv a)) (remap I U V f hf) :=
  remap_two I A.vertex su sv f hf (unrestrictedTest A U su f forth)

/-- Changing coordinates on the vertices suffices for graph incidence
on records. No comparison away from the respective active regions is used. -/
def recordTransport (I : Type v) (A : FreshAction G W X C) (U V : W → Prop)
    (su : ∀ g w, U w → U (A.vertex g w)) (sv : ∀ g w, V w → V (A.vertex g w))
    (f g : W → W) (hf : ∀ w, U w → V (f w)) (hg : ∀ w, V w → U (g w))
    (inv : ∀ w, U w → g (f w) = w) (inv' : ∀ w, V w → f (g w) = w)
    (forth : VertexTest A U f) (back : VertexTest A V g) :
    EF.Transport (supportedFrame A.vertex (fun a => actRecord (I:=I) (A.vertex a) U (su a)))
      (supportedFrame A.vertex (fun a => actRecord (I:=I) (A.vertex a) V (sv a))) := by
  let F := remap I U V f hf
  let J := remap I V U g hg
  have jf : ∀ x, J (F x) = x := remap_inv f g hf hg inv
  have fj : ∀ x, F (J x) = x := remap_inv g f hg hf inv'
  have inject : Function.Injective F :=
    fun x y h => (jf x).symm.trans ((congrArg J h).trans (jf y))
  have onto : Function.Surjective F := fun y => ⟨J y, fj y⟩
  refine supportLocalTransport _ _ _ _ F inject onto (recordForward I A U V su sv f hf forth) ?_
  intro D
  obtain ⟨E,hE⟩ := recordForward I A V U sv su g hg back D
  refine ⟨E, fun h hh x y => ?_⟩
  obtain ⟨k,hk,hx,hy⟩ := hE h hh (F x) (F y)
  refine ⟨k,hk,?_,?_⟩
  · change J (actRecord _ V _ (F x)) = actRecord _ U _ (J (F x)) at hx
    rw [jf] at hx
    exact (congrArg F hx.symm).trans (fj _)
  · change J (actRecord _ V _ (F y)) = actRecord _ U _ (J (F y)) at hy
    rw [jf] at hy
    exact (congrArg F hy.symm).trans (fj _)

end RecordTransport
end ZFF.Graph
