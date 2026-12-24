import Std

/-!
# Finite enumeration records for the upper injection

An object is presented by its membership predicate on X.  For each valid
enumeration e of its support, membership is constant on the diagram classes
over e.  A single classical choice, applied to the *set of available tags*,
retains all valid enumerations producing the chosen tag.  This selection
commutes with changes of coordinates even if the support has symmetries.

This module proves injectivity and equivariance from the indicated local
diagram hypotheses.  The particular coloured graph must supply those
hypotheses and the small diagram alphabet I.
-/

namespace ZFF.Graph

universe u v w t r

/-- A tag and a finite, unordered family of finite tuples. -/
structure Record (W : Type u) (I : Type v) where
  tag : I → Prop
  names : List W → Prop
  finite : ∃ es : List (List W), ∀ e, names e → e ∈ es

namespace Record

variable {W : Type u} {I : Type v}

/-- Direct image on the vertices, leaving the tag unchanged. -/
def map (f : W → W) (a : Record W I) : Record W I where
  tag := a.tag
  names e := ∃ d, a.names d ∧ d.map f = e
  finite := by
    obtain ⟨es, he⟩ := a.finite
    refine ⟨es.map (List.map f), ?_⟩
    rintro e ⟨d, hd, rfl⟩
    exact List.mem_map.mpr ⟨d, he d hd, rfl⟩

theorem ext {a b : Record W I} (h : a.tag = b.tag)
    (k : ∀ e, a.names e ↔ b.names e) : a = b := by
  have he : a.names = b.names := funext fun e => propext (k e)
  cases a
  cases b
  exact (by cases h; cases he; rfl)

end Record

/-- The applications have W = the enlarged visible region, A = supported
subsets of X, and I = indices for finite diagrams over a list of vertices. -/
structure DiagramData (G : Type r) (W : Type u) (X : Type w)
    (A : Type t) (I : Type v) where
  vertex : G → W → W
  point : G → X → X
  move : G → A → A
  onto : ∀ g y, ∃ x, point g x = y
  holds : A → X → Prop
  ext : ∀ a b, (∀ x, holds a x ↔ holds b x) → a = b
  holds_move : ∀ g a x, holds (move g a) (point g x) ↔ holds a x
  valid : A → List W → Prop
  exists_valid : ∀ a, ∃ e, valid a e
  finite_valid : ∀ a, ∃ es : List (List W), ∀ e, valid a e → e ∈ es
  valid_move : ∀ g a e, valid (move g a) e ↔
    ∃ d, valid a d ∧ d.map (vertex g) = e
  diagram : List W → X → I
  diagram_move : ∀ g e x, diagram (e.map (vertex g)) (point g x) = diagram e x
  orbit : ∀ e x y, diagram e x = diagram e y →
    ∃ g, e.map (vertex g) = e ∧ point g x = y
  support : ∀ a e, valid a e → ∀ g, e.map (vertex g) = e → move g a = a

namespace DiagramData

variable {G : Type r} {W : Type u} {X : Type w} {A : Type t} {I : Type v}
variable (D : DiagramData G W X A I)

/-- For a fixed enumeration, mark precisely the diagrams realized in a. -/
def tagAt (a : A) (e : List W) (i : I) : Prop :=
  ∃ x, D.holds a x ∧ D.diagram e x = i

theorem read_tag (a : A) (e : List W) (he : D.valid a e) (x : X) :
    D.tagAt a e (D.diagram e x) ↔ D.holds a x := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨g, fix, rfl⟩ := D.orbit e y x h
    have hit := (D.holds_move g a y).mpr hy
    rw [D.support a e he g fix] at hit
    exact hit
  · exact fun hx => ⟨x,hx,rfl⟩

theorem tagAt_move (g : G) (a : A) (e : List W) :
    D.tagAt (D.move g a) (e.map (D.vertex g)) = D.tagAt a e := by
  funext i
  apply propext
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, rfl⟩ := D.onto g y
    rw [D.diagram_move] at h
    exact ⟨x, (D.holds_move g a x).mp hy, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨D.point g x, (D.holds_move g a x).mpr hx, (D.diagram_move g e x).trans h⟩

def available (a : A) (s : I → Prop) : Prop :=
  ∃ e, D.valid a e ∧ D.tagAt a e = s

theorem available_move (g : G) (a : A) :
    D.available (D.move g a) = D.available a := by
  funext s
  apply propext
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨d, hd, rfl⟩ := (D.valid_move g a e).mp he
    exact ⟨d, hd, (D.tagAt_move g a d).symm.trans h⟩
  · rintro ⟨d, hd, h⟩
    exact ⟨d.map (D.vertex g), (D.valid_move g a _).mpr ⟨d, hd, rfl⟩,
      (D.tagAt_move g a d).trans h⟩

theorem exists_tag (a : A) : ∃ s, D.available a s := by
  obtain ⟨e, he⟩ := D.exists_valid a
  exact ⟨_, e, he, rfl⟩

/-- Choice is a function of the available set alone. -/
private noncomputable def pick (P : (I → Prop) → Prop) (h : ∃ s, P s) : I → Prop :=
  Classical.choose h

noncomputable def tag (a : A) : I → Prop :=
  pick (D.available a) (D.exists_tag a)

theorem tag_move (g : G) (a : A) : D.tag (D.move g a) = D.tag a := by
  unfold tag
  have eq : (⟨D.available (D.move g a), D.exists_tag (D.move g a)⟩ :
      {P : (I → Prop) → Prop // ∃ s, P s}) = ⟨D.available a, D.exists_tag a⟩ :=
    Subtype.ext (D.available_move g a)
  exact congrArg (fun p : {P : (I → Prop) → Prop // ∃ s, P s} =>
      pick p.val p.property) eq

theorem tag_spec (a : A) : D.available a (D.tag a) :=
  Classical.choose_spec (D.exists_tag a)

/-- All presentations yielding the chosen tag are kept, including ties. -/
noncomputable def code (a : A) : Record W I where
  tag := D.tag a
  names e := D.valid a e ∧ D.tagAt a e = D.tag a
  finite := by
    obtain ⟨es, h⟩ := D.finite_valid a
    exact ⟨es, fun e he => h e he.1⟩

theorem code_injective : Function.Injective D.code := by
  intro a b h
  obtain ⟨e, he, ht⟩ := D.tag_spec a
  have ha : (D.code a).names e := ⟨he, ht⟩
  have hb : (D.code b).names e := h ▸ ha
  have tag_eq : D.tagAt a e = D.tagAt b e :=
    ht.trans ((congrArg Record.tag h).trans hb.2.symm)
  apply D.ext a b
  intro x
  rw [← D.read_tag a e he x, ← D.read_tag b e hb.1 x, tag_eq]

theorem code_equivariant (g : G) (a : A) :
    D.code (D.move g a) = (D.code a).map (D.vertex g) := by
  apply Record.ext (D.tag_move g a)
  intro e
  constructor
  · rintro ⟨he, h⟩
    obtain ⟨d, hd, rfl⟩ := (D.valid_move g a e).mp he
    exact ⟨d, ⟨hd, (D.tagAt_move g a d).symm.trans (h.trans (D.tag_move g a))⟩, rfl⟩
  · rintro ⟨d, ⟨hd, h⟩, rfl⟩
    exact ⟨(D.valid_move g a _).mpr ⟨d, hd, rfl⟩,
      (D.tagAt_move g a d).trans (h.trans (D.tag_move g a).symm)⟩

theorem upper_injection :
    ∃ f : A → Record W I, Function.Injective f ∧
      ∀ g a, f (D.move g a) = (f a).map (D.vertex g) :=
  ⟨D.code, D.code_injective, D.code_equivariant⟩

end DiagramData
end ZFF.Graph

namespace ZFF.Graph.CantorBernstein
universe r s t
variable {G : Type r} {A : Type s} {B : Type t}
variable (i : A → B) (j : B → A)

inductive Reach : A → Prop where
  | start (a : A) : (¬ ∃ b, j b = a) → Reach a
  | step {a : A} : Reach a → Reach (j (i a))

def Link (a : A) (b : B) : Prop :=
  (Reach i j a ∧ i a = b) ∨ (¬Reach i j a ∧ j b = a)

theorem total (a : A) : ∃ b, Link i j a b := by
  by_cases h : Reach i j a
  · exact ⟨_, .inl ⟨h, rfl⟩⟩
  · have h' : ∃ b, j b = a := Classical.byContradiction (fun hn => h (.start a hn))
    obtain ⟨b,hb⟩ := h'
    exact ⟨b, .inr ⟨h, hb⟩⟩

theorem unique_right (hj : Function.Injective j) {a : A} {b b' : B}
    (h : Link i j a b) (h' : Link i j a b') : b = b' := by
  rcases h with ⟨r, eq⟩ | ⟨r, eq⟩ <;> rcases h' with ⟨s, e⟩ | ⟨s, e⟩
  · exact eq.symm.trans e
  · exact False.elim (s r)
  · exact False.elim (r s)
  · exact hj (eq.trans e.symm)

theorem unique_left (hi : Function.Injective i) {a a' : A} {b : B}
    (h : Link i j a b) (h' : Link i j a' b) : a = a' := by
  rcases h with ⟨r, eq⟩ | ⟨r, eq⟩ <;> rcases h' with ⟨s, e⟩ | ⟨s, e⟩
  · exact hi (eq.trans e.symm)
  · exact False.elim (s (((congrArg j eq).trans e) ▸ Reach.step r))
  · exact False.elim (r (((congrArg j e).trans eq) ▸ Reach.step s))
  · exact eq.symm.trans e

theorem covers (hj : Function.Injective j) (b : B) : ∃ a, Link i j a b := by
  by_cases h : ∃ a, Reach i j a ∧ i a = b
  · obtain ⟨a, r⟩ := h
    exact ⟨a, .inl r⟩
  · refine ⟨j b, .inr ⟨?_, rfl⟩⟩
    intro he
    generalize eq : j b = u at he
    cases he with
    | start a h0 => exact h0 ⟨b, eq⟩
    | @step a ha => exact h ⟨a, ha, hj eq.symm⟩

variable (act : G → A → A) (other : G → B → B)
variable (inv : ∀ g, ∃ h, ∀ a, act h (act g a) = a)
variable (ei : ∀ g a, i (act g a) = other g (i a))
variable (ej : ∀ g b, j (other g b) = act g (j b))

include inv ei ej in
theorem reach_map (g : G) (a : A) (ha : Reach i j a) :
    Reach i j (act g a) := by
  induction ha with
  | start a hn =>
    apply Reach.start
    rintro ⟨b, eq⟩
    obtain ⟨h, hg⟩ := inv g
    exact hn ⟨other h b, by rw [ej,eq,hg]⟩
  | step ha ih =>
    rw [← ej, ← ei]
    exact Reach.step ih

include inv ei ej in
theorem link_map (g : G) {a : A} {b : B} (h : Link i j a b) :
    Link i j (act g a) (other g b) := by
  rcases h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩
  · exact .inl ⟨reach_map i j act other inv ei ej g a ha, ei g a⟩
  · refine .inr ⟨?_, ej g b⟩
    intro hv
    obtain ⟨g', hg⟩ := inv g
    have hr := reach_map i j act other inv ei ej g' _ hv
    rw [hg] at hr
    exact ha hr

include inv ei ej in
/-- Two equivariant injections give an equivariant bijection. -/
theorem equivariant (hi : Function.Injective i) (hj : Function.Injective j) :
    ∃ f : A → B, Function.Injective f ∧ Function.Surjective f ∧
      ∀ g a, f (act g a) = other g (f a) := by
  let f : A → B := fun a => Classical.choose (total i j a)
  have hf : ∀ a, Link i j a (f a) := fun a => Classical.choose_spec (total i j a)
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a a' he
    exact unique_left i j hi (hf a) (he.symm ▸ hf a')
  · intro b
    obtain ⟨a, ha⟩ := covers i j hj b
    exact ⟨a, unique_right i j hj (hf a) ha⟩
  · intro g a
    exact unique_right i j hj (hf _) (link_map i j act other inv ei ej g (hf a))

end ZFF.Graph.CantorBernstein

namespace ZFF.Graph
universe u v
variable {W : Type u} {I : Type v}

def ValidRecord (U : W → Prop) (r : Record W I) : Prop :=
  ∀ e, r.names e → ∀ w, w ∈ e → U w

def actRecord (f : W → W) (U : W → Prop) (h : ∀ w, U w → U (f w))
    (r : {r : Record W I // ValidRecord U r}) : {r : Record W I // ValidRecord U r} := by
  refine ⟨r.val.map f, ?_⟩
  rintro e ⟨d, hd, rfl⟩ w hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact h v (r.property d hd v hv)

end ZFF.Graph
