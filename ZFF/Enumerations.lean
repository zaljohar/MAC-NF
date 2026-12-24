import ZFF.SupportIntersection
import ZFF.Records

/-!
The finite presentations in a record are the shortest lists supporting a
subset. Their underlying set is its least support. This realizes the
enumeration hypotheses of DiagramData from the graph action itself.
-/
namespace ZFF.Graph.FreshAction

universe u v w z t

variable {G : Type u} {W : Type v} {X : Type w} {C : Type z} {I : Type t}
variable (P : FreshAction G W X C)

theorem vertex_right (g : G) (v : W) : P.vertex g (P.vertex (P.inv g) v) = v := by
  apply P.vertex_inj (P.inv g)
  rw [P.vertex_left]

theorem point_left (g : G) (x : X) : P.point (P.inv g) (P.point g x) = x := by
  let y := P.point (P.inv (P.inv g)) x
  have hy : P.point (P.inv g) y = x := P.point_right (P.inv g) x
  have h := P.point_right g y
  rw [hy] at h
  exact (congrArg (P.point (P.inv g)) h).trans hy

def push (g : G) (Y : X → Prop) (x : X) : Prop := Y (P.point (P.inv g) x)

theorem supports_forward {E : List W} {Y : X → Prop} (g : G) (s : P.supports Y E) :
    P.supports (P.push g Y) (E.map (P.vertex g)) := by
  intro k hk x
  have hf : P.fixes (P.mul (P.inv g) (P.mul k g)) E := by
    intro v hv
    rw [P.vertex_mul, P.vertex_mul,
      hk _ (List.mem_map.mpr ⟨v, hv, rfl⟩), P.vertex_left]
  have h := s _ hf (P.point (P.inv g) x)
  rw [P.point_mul, P.point_mul, P.point_right] at h
  exact h

theorem supports_backward {E : List W} {Y : X → Prop} (g : G)
    (s : P.supports (P.push g Y) E) : P.supports Y (E.map (P.vertex (P.inv g))) := by
  intro k hk x
  have hf : P.fixes (P.mul g (P.mul k (P.inv g))) E := by
    intro v hv
    rw [P.vertex_mul, P.vertex_mul,
      hk _ (List.mem_map.mpr ⟨v, hv, rfl⟩), P.vertex_right]
  have h := s _ hf (P.point g x)
  unfold push at h
  rw [P.point_mul, P.point_mul, P.point_left, P.point_left] at h
  exact h

def shortest (Y : X → Prop) (E : List W) : Prop :=
  P.supports Y E ∧ ∀ D, P.supports Y D → E.length ≤ D.length

theorem exists_shortest {Y : X → Prop} {E : List W} (h : P.supports Y E) :
    ∃ D, P.shortest Y D := by
  classical
  suffices aux : ∀ n (L : List W), L.length = n → P.supports Y L → ∃ D, P.shortest Y D from
    aux E.length E rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L eq s
    by_cases hmin : ∀ D, P.supports Y D → L.length ≤ D.length
    · exact ⟨L, s, hmin⟩
    obtain ⟨D, hD⟩ := Classical.not_forall.mp hmin
    obtain ⟨sd, lt⟩ := Classical.not_imp.mp hD
    rw [eq] at lt
    exact ih _ (Nat.lt_of_not_ge lt) D rfl sd

theorem shortest_least {Y : X → Prop} {E : List W} (h : P.shortest Y E) :
    P.least Y E := by
  refine ⟨h.1, ?_⟩
  intro D sd v hv
  apply Classical.byContradiction
  intro vd
  have le := h.2 _ (P.delete_of_second h.1 sd vd)
  exact Nat.not_lt_of_ge le (erase_shorter E v hv)

private def words (L : List W) : Nat → List (List W)
  | 0 => [[]]
  | n+1 => L.flatMap (fun x => (words L n).map (fun d => x :: d))

private theorem mem_words (L D : List W) (sub : ∀ x ∈ D, x ∈ L) :
    D ∈ words L D.length := by
  induction D with
  | nil => exact List.mem_cons.mpr (.inl rfl)
  | cons a D ih =>
    have h := ih (fun x hx => sub x (List.mem_cons.mpr (.inr hx)))
    rw [List.length_cons, words]
    exact List.mem_flatMap.mpr ⟨a, sub a (List.mem_cons.mpr (.inl rfl)),
      List.mem_map.mpr ⟨D, h, rfl⟩⟩

theorem finite_shortest {Y : X → Prop} {E : List W} (h : P.supports Y E) :
    ∃ es : List (List W), ∀ d, P.shortest Y d → d ∈ es := by
  obtain ⟨L, hL⟩ := P.exists_shortest h
  refine ⟨words L L.length, ?_⟩
  intro d hd
  have eq : L.length = d.length := Nat.le_antisymm (hL.2 d hd.1) (hd.2 L hL.1)
  rw [eq]
  exact mem_words L d ((P.shortest_least hd).2 L hL.1)

theorem shortest_move (g : G) (Y : X → Prop) (E : List W) :
    P.shortest (P.push g Y) E ↔ ∃ D, P.shortest Y D ∧ D.map (P.vertex g) = E := by
  constructor
  · intro h
    refine ⟨E.map (P.vertex (P.inv g)), ⟨P.supports_backward g h.1, ?_⟩, ?_⟩
    · intro D sd
      have le := h.2 _ (P.supports_forward g sd)
      rw [List.length_map] at le ⊢
      exact le
    · rw [List.map_map]
      have eq : P.vertex g ∘ P.vertex (P.inv g) = id := funext (P.vertex_right g)
      rw [eq, List.map_id]
  · rintro ⟨D, hd, rfl⟩
    refine ⟨P.supports_forward g hd.1, ?_⟩
    intro L sl
    have le := hd.2 _ (P.supports_backward g sl)
    rw [List.length_map] at le ⊢
    exact le

/-- Every subset with a finite support. -/
def Supported := {Y : X → Prop // ∃ E, P.supports Y E}

def moveSubset (g : G) (Y : P.Supported) : P.Supported :=
  ⟨P.push g Y.val, by
    obtain ⟨E, h⟩ := Y.property
    exact ⟨_, P.supports_forward g h⟩⟩

/-- All remaining conditions on the diagram alphabet are stated here. -/
structure Alphabet (I : Type t) where
  read : List W → X → I
  equivariant : ∀ g e x, read (e.map (P.vertex g)) (P.point g x) = read e x
  orbits : ∀ e x y, read e x = read e y → ∃ g, P.fixes g e ∧ P.point g x = y

def diagrams (A : P.Alphabet I) : DiagramData G W X P.Supported I where
  vertex := P.vertex
  point := P.point
  move := P.moveSubset
  onto g y := ⟨_, P.point_right g y⟩
  holds Y := Y.val
  ext _ _ h := Subtype.ext (funext (fun x => propext (h x)))
  holds_move g Y x := by
    change Y.val (P.point (P.inv g) (P.point g x)) ↔ Y.val x
    rw [P.point_left]
  valid Y := P.shortest Y.val
  exists_valid Y := by
    obtain ⟨E, h⟩ := Y.property
    exact P.exists_shortest h
  finite_valid Y := by
    obtain ⟨E, h⟩ := Y.property
    exact P.finite_shortest h
  valid_move g Y := P.shortest_move g Y.val
  diagram := A.read
  diagram_move := A.equivariant
  orbit e x y he := by
    obtain ⟨g, hg, hx⟩ := A.orbits e x y he
    exact ⟨g, (List.map_congr_left (g := id) hg).trans (List.map_id e), hx⟩
  support Y e he g hg := by
    have fixes : P.fixes g e := List.map_inj_left.mp (hg.trans (List.map_id e).symm)
    apply Subtype.ext
    funext x
    apply propext
    change Y.val (P.point (P.inv g) x) ↔ Y.val x
    have st := he.1 g fixes (P.point (P.inv g) x)
    rw [P.point_right] at st
    exact st.symm

/-- The record code uses only vertices in the closed one-step expansion. -/
theorem local_upper_injection (A : P.Alphabet I) {V : W → Prop}
    (cover : P.coveredBy V) (stable : ∀ g w, V w → V (P.vertex g w)) :
    ∃ f : P.Supported → Record W I, Function.Injective f ∧
      (∀ g Y, f (P.moveSubset g Y) = (f Y).map (P.vertex g)) ∧
      ∀ Y e, (f Y).names e → ∀ w ∈ e, P.expanded V w := by
  refine ⟨(P.diagrams A).code, (P.diagrams A).code_injective,
    (P.diagrams A).code_equivariant, ?_⟩
  intro Y e he
  have hs : P.shortest Y.val e := he.1
  exact P.least_local (P.shortest_least hs) cover stable

end ZFF.Graph.FreshAction
