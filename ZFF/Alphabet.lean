import ZFF.Enumerations

/-!
An explicit diagram alphabet for finite families of vertex tuples.
Over a list of anchors E we record each colour and the equality and edge
bits against subsequent entries and E. Hidden colours do not appear.
-/
namespace ZFF.Graph

universe u v w z s t r
variable {G : Type u} {W : Type v} {X : Type w} {C : Type z} {J : Type s} {B : Type t}

namespace Record

/-- A presentation enumerates precisely the names of the record. -/
def presents (r : Record W J) (L : List (List W)) : Prop :=
  ∀ d, d ∈ L ↔ r.names d

theorem has_presentation (r : Record W J) : ∃ L, r.presents L := by
  classical
  obtain ⟨L, hL⟩ := r.finite
  refine ⟨L.filter (fun d => decide (r.names d)), ?_⟩
  intro d
  rw [List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun hd => ⟨hL d hd, hd⟩⟩

theorem presents_map {r : Record W J} {L : List (List W)} (h : r.presents L) (f : W → W) :
    (r.map f).presents (L.map (List.map f)) := by
  intro d
  constructor
  · intro hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact ⟨e, (h e).mp he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact List.mem_map.mpr ⟨e, (h e).mpr he, rfl⟩

theorem same_presentation {r r' : Record W J} {L : List (List W)}
    (h : r.presents L) (h' : r'.presents L) (tag : r.tag = r'.tag) : r = r' :=
  Record.ext tag (fun d => (h d).symm.trans (h' d))

theorem shapes_map (L : List (List W)) (f : W → W) :
    (L.map (List.map f)).map List.length = L.map List.length := by
  rw [List.map_map]
  exact List.map_congr_left (fun _ _ => List.length_map f)

theorem rebuild {L K : List (List W)}
    (hs : L.map List.length = K.map List.length) (hf : L.flatten = K.flatten) : L = K := by
  induction L generalizing K with
  | nil =>
    cases K with
    | nil => rfl
    | cons => contradiction
  | cons x L ih =>
    cases K with
    | nil => contradiction
    | cons y K =>
      obtain ⟨len, rest⟩ := List.cons.inj hs
      obtain ⟨hxy, ht⟩ := List.append_inj hf len
      rw [hxy, ih rest ht]

end Record

/-- The only unrestricted bit set here is the tag of the old record. -/
abbrev AlphabetIndex (J : Type s) (B : Type t) :=
  (J → Prop) × List Nat × List (B × List (Prop × Prop))

namespace FreshAction

/-- A carrier represented by tagged families of tuples with entries in V.
The palette needs to distinguish only colours that occur inside V. -/
structure Presentation (P : FreshAction G W X C) (V : W → Prop) (J : Type s) (B : Type t) where
  seed : G
  stable : ∀ g w, V w → V (P.vertex g w)
  code : X → Record W J
  injective : Function.Injective code
  valid : ∀ x, ValidRecord V (code x)
  equivariant : ∀ g x, code (P.point g x) = (code x).map (P.vertex g)
  palette : C → B
  faithful : ∀ a b, V a → V b →
    palette (P.color a) = palette (P.color b) → P.color a = P.color b

namespace Presentation
variable {P : FreshAction G W X C} {V : W → Prop} (D : P.Presentation V J B)

theorem inside {x : X} {L : List (List W)} (hL : (D.code x).presents L) :
    ∀ a ∈ L.flatten, V a := by
  intro a ha
  obtain ⟨d, hd, had⟩ := List.mem_flatten.mp ha
  exact D.valid x d ((hL d).mp hd) a had

include D in
theorem covered : P.coveredBy V := by
  intro x
  obtain ⟨L, hL⟩ := (D.code x).has_presentation
  refine ⟨L.flatten, ?_, D.inside hL⟩
  intro g hg
  apply D.injective
  rw [D.equivariant]
  have eq : L.map (List.map (P.vertex g)) = L := by
    apply Eq.trans _ (List.map_id L)
    apply List.map_congr_left
    intro d hd
    apply Eq.trans _ (List.map_id d)
    exact List.map_congr_left (fun w hw => hg w (List.mem_flatten.mpr ⟨d, hd, hw⟩))
  have hmap := Record.presents_map hL (P.vertex g)
  rw [eq] at hmap
  exact Record.same_presentation hmap hL rfl

def row (a : W) (L : List W) : B × List (Prop × Prop) :=
  (D.palette (P.color a), L.map (fun b => (a = b, P.edge a b)))

def trace (E : List W) : List W → List (B × List (Prop × Prop))
  | [] => []
  | a :: l => D.row a (l ++ E) :: trace E l

theorem row_map (g : G) (x : W) (L : List W) :
    D.row (P.vertex g x) (L.map (P.vertex g)) = D.row x L := by
  unfold row
  rw [P.color_map, List.map_map]
  apply Prod.ext
  · rfl
  apply List.map_congr_left
  intro w _
  exact Prod.ext (propext ⟨P.vertex_inj g, congrArg (P.vertex g)⟩)
    (propext (P.edge_map g x w))

theorem trace_map (g : G) (E l : List W) :
    D.trace (E.map (P.vertex g)) (l.map (P.vertex g)) = D.trace E l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, trace, trace, ← List.map_append, D.row_map, ih]

/-- Extend a match of the tail by one vertex. Repeated or anchored vertices
are already forced to coincide by the equality bits. -/
theorem match_row {a b : W} {L : List W} (va : V a) (vb : V b)
    (h : D.row a L = D.row b L) :
    ∃ g, P.fixes g L ∧ P.vertex g a = b := by
  obtain ⟨hc, held⟩ := Prod.mk.inj h
  have hb := List.map_inj_left.mp held
  have eq : ∀ w ∈ L, a = w ↔ b = w :=
    fun w hw => Iff.of_eq (Prod.mk.inj (hb w hw)).1
  have ed : ∀ w ∈ L, P.edge a w ↔ P.edge b w :=
    fun w hw => Iff.of_eq (Prod.mk.inj (hb w hw)).2
  by_cases he : a = b
  · exact ⟨P.mul (P.inv D.seed) D.seed,
      fun w _ => (P.vertex_mul _ _ w).trans (P.vertex_left _ _),
      (P.vertex_mul _ _ a).trans ((P.vertex_left _ _).trans he)⟩
  have ha : a ∉ L := fun ha => he ((eq a ha).mp rfl).symm
  have hbn : b ∉ L := fun hbn => he ((eq b hbn).mpr rfl)
  exact P.extend L a b ha hbn (D.faithful a b va vb hc) ed

theorem match_trace (E l r : List W) (vl : ∀ w ∈ l, V w) (vr : ∀ w ∈ r, V w)
    (h : D.trace E l = D.trace E r) :
    ∃ g, P.fixes g E ∧ l.map (P.vertex g) = r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact ⟨P.mul (P.inv D.seed) D.seed,
        fun w _ => (P.vertex_mul _ _ w).trans (P.vertex_left _ _), rfl⟩
    | cons => contradiction
  | cons x l ih =>
    cases r with
    | nil => contradiction
    | cons y r =>
      obtain ⟨hr, ht⟩ := List.cons.inj h
      obtain ⟨g, hg, hgr⟩ := ih r
        (fun w hw => vl w (List.mem_cons.mpr (.inr hw)))
        (fun w hw => vr w (List.mem_cons.mpr (.inr hw))) ht
      have he : E.map (P.vertex g) = E :=
        (List.map_congr_left (g := id) hg).trans (List.map_id E)
      have row' := D.row_map g x (l ++ E)
      rw [List.map_append, hgr, he] at row'
      obtain ⟨k, hk, hkx⟩ := D.match_row
        (D.stable g x (vl x (List.mem_cons.mpr (.inl rfl))))
        (vr y (List.mem_cons.mpr (.inl rfl))) (row'.trans hr)
      refine ⟨P.mul k g, ?_, ?_⟩
      · intro w hw
        rw [P.vertex_mul, hg w hw]
        exact hk w (List.mem_append.mpr (.inr hw))
      · rw [List.map_cons, P.vertex_mul, hkx]
        have eq : P.vertex (P.mul k g) = P.vertex k ∘ P.vertex g :=
          funext (P.vertex_mul k g)
        rw [eq, ← List.map_map, hgr]
        have tailEq : r.map (P.vertex k) = r :=
          (List.map_congr_left (g := id) (fun w hw => hk w (List.mem_append.mpr (.inl hw)))).trans
            (List.map_id r)
        rw [tailEq]

def optionSet (E : List W) (x : X) (i : AlphabetIndex J B) : Prop :=
  ∃ L, (D.code x).presents L ∧
    ((D.code x).tag, L.map List.length, D.trace E L.flatten) = i

theorem available (E : List W) (x : X) : ∃ i, D.optionSet E x i := by
  obtain ⟨L, hL⟩ := (D.code x).has_presentation
  exact ⟨_, L, hL, rfl⟩

theorem forward (g : G) (E : List W) (x : X) (i : AlphabetIndex J B)
    (h : D.optionSet E x i) :
    D.optionSet (E.map (P.vertex g)) (P.point g x) i := by
  obtain ⟨L, hL, rfl⟩ := h
  have hm := Record.presents_map hL (P.vertex g)
  rw [← D.equivariant] at hm
  refine ⟨_, hm, ?_⟩
  rw [D.equivariant, Record.shapes_map, ← List.map_flatten, D.trace_map]
  rfl

theorem option_move (g : G) (E : List W) (x : X) :
    D.optionSet (E.map (P.vertex g)) (P.point g x) = D.optionSet E x := by
  funext i
  apply propext
  constructor
  · intro h
    have h' := D.forward (P.inv g) _ _ i h
    have inv : P.vertex (P.inv g) ∘ P.vertex g = id := funext (P.vertex_left g)
    rw [P.point_left, List.map_map, inv, List.map_id] at h'
    exact h'
  · exact D.forward g E x i

private noncomputable def chooseOne (a : {p : AlphabetIndex J B → Prop // ∃ i, p i}) :
    AlphabetIndex J B := Classical.choose a.property

noncomputable def read (E : List W) (x : X) : AlphabetIndex J B :=
  chooseOne ⟨D.optionSet E x, D.available E x⟩

theorem read_spec (E : List W) (x : X) : D.optionSet E x (D.read E x) :=
  Classical.choose_spec (D.available E x)

theorem read_move (g : G) (E : List W) (x : X) :
    D.read (E.map (P.vertex g)) (P.point g x) = D.read E x :=
  congrArg chooseOne (Subtype.ext (D.option_move g E x))

theorem read_orbit (E : List W) (x y : X) (he : D.read E x = D.read E y) :
    ∃ g, P.fixes g E ∧ P.point g x = y := by
  obtain ⟨L, hL, a⟩ := D.read_spec E x
  obtain ⟨K, hK, b⟩ := D.read_spec E y
  obtain ⟨tag, diagrams⟩ := Prod.mk.inj ((a.trans he).trans b.symm)
  obtain ⟨shapes, ht⟩ := Prod.mk.inj diagrams
  obtain ⟨g, hg, eq⟩ := D.match_trace E _ _ (D.inside hL) (D.inside hK) ht
  rw [List.map_flatten] at eq
  have matchL := Record.rebuild ((Record.shapes_map L (P.vertex g)).trans shapes) eq
  have hm := Record.presents_map hL (P.vertex g)
  rw [matchL] at hm
  refine ⟨g, hg, D.injective ?_⟩
  rw [D.equivariant]
  exact Record.same_presentation hm hK tag

noncomputable def alphabet : P.Alphabet (AlphabetIndex J B) where
  read := D.read
  equivariant := D.read_move
  orbits := D.read_orbit

/-- A change of index set needs only an injection of the explicit alphabet. -/
noncomputable def reindex {I : Type r} (j : AlphabetIndex J B → I)
    (inj : Function.Injective j) : P.Alphabet I where
  read E x := j (D.read E x)
  equivariant g E x := congrArg j (D.read_move g E x)
  orbits E x y he := D.read_orbit E x y (inj he)

end Presentation
end FreshAction
end ZFF.Graph
