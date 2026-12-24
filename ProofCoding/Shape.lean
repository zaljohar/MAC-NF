import ProofCoding.Rows
import BoffaF.Reverse

/-!
# Arithmetic shape conditions for a typed derivation

The six line columns are supplemented by two ternary tables of atomic
labels (tags 6 and 7) and a type table (tag 8). The check enforces
uniqueness of the outer constructor, strict descent to each formula
child, and a single bounded type for every variable in the context.

No axiom or ambiguity assertion follows from a constructor tag. The
semantic obligations that use those assertions are recorded separately.
-/

namespace BoffaF.Obstruction.PA.Shape
open FirstOrder Language ProofTrace
open Rows (F col2 col3 columns varT)
open Columns (slots ltF leF)

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

variable {D : BM}
abbrev Params (D : BM) := Fin 2 → NatIn D
abbrev Col := F (Fin 2) 3
abbrev Mark := F (Fin 2) 1

/-- An atomic label occupies the first position in its table. -/
def atomicF : Mark :=
  .ex (.ex ((slots (col3 6) ![0,1,2]) ⊔ (slots (col3 7) ![0,1,2])))

/-- Compound labels occupy the third position. -/
def occursF (p : Col) : Mark := .ex (.ex (slots p ![1,2,0]))

def apartF (p q : Mark) : Mark :=
  .all (.imp (slots p ![1]) (slots q ![1]).not)

def keyF (p : Col) : Mark :=
  let matchArgs : F (Fin 2) 6 :=
    ((varT 2).bdEqual (varT 4)) ⊓ ((varT 3).bdEqual (varT 5))
  let body : F (Fin 2) 6 := (slots p ![2,3,1]).imp ((slots p ![4,5,1]).imp matchArgs)
  body.all.all.all.all.all

def descentF : Mark :=
  let both : F (Fin 2) 4 :=
    ((slots columns.impForm ![2,3,1]) ⊔ (slots columns.iffForm ![2,3,1])).imp
      (ltF 2 1 ⊓ ltF 3 1)
  let universal : F (Fin 2) 4 := (slots columns.allForm ![2,3,1]).imp (ltF 3 1)
  (both ⊓ universal).all.all.all

def shapeF : Mark :=
  let i := occursF columns.impForm
  let b := occursF columns.iffForm
  let u := occursF columns.allForm
  (atomicF ⊔ (i ⊔ (b ⊔ u))).not ⊓
    (apartF atomicF (i ⊔ (b ⊔ u)) ⊓
    (apartF i (b ⊔ u) ⊓
    (apartF b u ⊓
    (keyF columns.impForm ⊓
    (keyF columns.iffForm ⊓
    (keyF columns.allForm ⊓ descentF))))))

def typesF : F (Fin 2) 2 :=
  let admits : F (Fin 2) 4 := leF 3 1 ⊓ slots (col2 8) ![2,3]
  let onlyType : F (Fin 2) 5 :=
    (leF 4 1 ⊓ slots (col2 8) ![2,4]).imp ((varT 4).bdEqual (varT 3))
  .all (.imp (ltF 2 0) (.ex (admits ⊓ onlyType.all)))

def Atomic (v : Params D) (f : NatIn D) : Prop :=
  ∃ i j, (col3 6).Realize v ![f,i,j] ∨ (col3 7).Realize v ![f,i,j]

abbrev Rel (D : BM) := NatIn D → NatIn D → NatIn D → Prop

def Occurs (r : Rel D) (f : NatIn D) : Prop := ∃ x y, r x y f

def Key (r : Rel D) : Prop :=
  ∀ f a b x y, r a b f → r x y f → a = x ∧ b = y

def ShapeOK (t : ProofTrace D) (v : Params D) : Prop :=
  let i := Occurs t.impForm
  let b := Occurs t.iffForm
  let u := Occurs t.allForm
  (¬ (Atomic v t.bot ∨ i t.bot ∨ b t.bot ∨ u t.bot)) ∧
  (∀ f, Atomic v f → ¬ (i f ∨ b f ∨ u f)) ∧
  (∀ f, i f → ¬ (b f ∨ u f)) ∧
  (∀ f, b f → ¬ u f) ∧
  Key t.impForm ∧ Key t.iffForm ∧ Key t.allForm ∧
  ∀ f a d, ((t.impForm a d f ∨ t.iffForm a d f) → a < f ∧ d < f) ∧
    (t.allForm a d f → d < f)

def TypeOK (v : Params D) (m k : NatIn D) : Prop :=
  ∀ i, i < m → ∃! t, t ≤ k ∧ (col2 8).Realize v ![i,t]

theorem types_iff (v : Params D) (m k : NatIn D) :
    typesF.Realize v ![m,k] ↔ TypeOK v m k := by
  simp only [typesF,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_inf,BoundedFormula.realize_ex,BoundedFormula.realize_bdEqual,
    Columns.leF_iff,Columns.ltF_iff,Columns.pick2,Rows.var_val,TypeOK,ExistsUnique] <;> rfl

theorem shape_iff (v : Params D) (l w f : NatIn D) :
    shapeF.Realize v ![f] ↔ ShapeOK (columns.decode v l w f) v := by
  simp only [shapeF,apartF,descentF,keyF,BoundedFormula.realize_inf,
    BoundedFormula.realize_all,BoundedFormula.realize_imp,BoundedFormula.realize_not,
    Columns.pick1,BoundedFormula.realize_sup,Columns.pick3,Columns.ltF_iff,
    BoundedFormula.realize_bdEqual,Rows.var_val,atomicF,occursF,BoundedFormula.realize_ex,
    ShapeOK,Key,Occurs,Atomic,Columns.decode_impForm,Columns.decode_iffForm,
    Columns.decode_allForm] <;> rfl

/-- The variable typing itself is an internal graph, with its range
bounded by the selected height. -/
noncomputable def typing (v : Params D) (m k : NatIn D) (ok : TypeOK v m k) :
    Typing D m k where
  rel := entry (binary_table v (col2 8))
  bounded := bounded_entry _
  typed := by
    intro i hi
    simp only [binary_table_iff]
    exact ok i hi

noncomputable def equalLabels (v : Params D) := ternary_table v (col3 6)
noncomputable def memLabels (v : Params D) := ternary_table v (col3 7)

section Labels

variable {c : Chain D} {s m k : NatIn D} {T : c.Segment s k} {L : Typing D m k}
  {A : Assignments T L} {v : Params D}

theorem marked (B : Atoms A (equalLabels v) (memLabels v)) (f : NatIn D)
    (ρ : D) (h : entry B.table f.val ρ) : Atomic v f := by
  have hρ := (B.guarded _ _ h).2
  obtain ⟨i,_,j,_,x,_,y,_,_,_,a⟩ := (B.spec f ρ hρ).mp h
  refine ⟨i,j,?_⟩
  rcases a with ⟨e,_⟩ | ⟨e,_⟩
  · exact .inl ((ternary_table_iff v (col3 6) f i j).mp e)
  · exact .inr ((ternary_table_iff v (col3 7) f i j).mp e)

/-- Every permitted atomic truth table gives the same disjointness
argument. A false atomic formula requires no entry in that table. -/
theorem wellFormed {t : ProofTrace D} (ok : ShapeOK t v)
    (B : Atoms A (equalLabels v) (memLabels v)) : t.SyntaxOK B.table := by
  obtain ⟨bot,atom,imp,bi,kimp,kiff,kall,smaller⟩ := ok
  refine ⟨?_,fun a b f e => (smaller f a b).1 (.inl e),
    fun a b f e => (smaller f a b).1 (.inr e),fun a b f => (smaller f a b).2⟩
  intro f x y hx hy
  cases hx with
  | atom ρ h =>
    have h' := marked B f ρ h
    cases hy with
    | atom => rfl
    | bottom e => exact (bot (.inl (e ▸ h'))).elim
    | imp a b e => exact (atom f h' (.inl ⟨a,b,e⟩)).elim
    | bicond a b e => exact (atom f h' (.inr (.inl ⟨a,b,e⟩))).elim
    | universal a b e => exact (atom f h' (.inr (.inr ⟨a,b,e⟩))).elim
  | bottom e =>
    subst f
    cases hy with
    | atom ρ h => exact (bot (.inl (marked B _ ρ h))).elim
    | bottom => rfl
    | imp a b h => exact (bot (.inr (.inl ⟨a,b,h⟩))).elim
    | bicond a b h => exact (bot (.inr (.inr (.inl ⟨a,b,h⟩)))).elim
    | universal a b h => exact (bot (.inr (.inr (.inr ⟨a,b,h⟩)))).elim
  | imp a b h =>
    have u : Occurs t.impForm f := ⟨a,b,h⟩
    cases hy with
    | atom ρ e => exact (atom f (marked B f ρ e) (.inl u)).elim
    | bottom e => exact (bot (.inr (.inl (e ▸ u)))).elim
    | imp x y e =>
      obtain ⟨rfl,rfl⟩ := kimp f a b x y h e
      rfl
    | bicond x y e => exact (imp f u (.inl ⟨x,y,e⟩)).elim
    | universal x y e => exact (imp f u (.inr ⟨x,y,e⟩)).elim
  | bicond a b h =>
    have u : Occurs t.iffForm f := ⟨a,b,h⟩
    cases hy with
    | atom ρ e => exact (atom f (marked B f ρ e) (.inr (.inl u))).elim
    | bottom e => exact (bot (.inr (.inr (.inl (e ▸ u))))).elim
    | imp x y e => exact (imp f ⟨x,y,e⟩ (.inl u)).elim
    | bicond x y e =>
      obtain ⟨rfl,rfl⟩ := kiff f a b x y h e
      rfl
    | universal x y e => exact (bi f u ⟨x,y,e⟩).elim
  | universal a b h =>
    have u : Occurs t.allForm f := ⟨a,b,h⟩
    cases hy with
    | atom ρ e => exact (atom f (marked B f ρ e) (.inr (.inr u))).elim
    | bottom e => exact (bot (.inr (.inr (.inr (e ▸ u))))).elim
    | imp x y e => exact (imp f ⟨x,y,e⟩ (.inr u)).elim
    | bicond x y e => exact (bi f ⟨x,y,e⟩ u).elim
    | universal x y e =>
      obtain ⟨rfl,rfl⟩ := kall f a b x y h e
      rfl

end Labels

/-! ## A single arithmetic predicate

Slot order after the packet number is a, b, last, width, bottom,
variable count, height. These are selected jointly, so an accepted
line table cannot be replaced by a different one at the typing step. -/

structure Header (D : BM) where
  rows : Rows.Header D
  varCount : NatIn D
  height : NatIn D

def Header.params (h : Header D) : Params D := ![h.rows.a,h.rows.b]

noncomputable def Header.trace (h : Header D) := h.rows.trace

def Header.OK (h : Header D) : Prop :=
  h.trace.IsRefutation ∧ ShapeOK h.trace h.params ∧ TypeOK h.params h.varCount h.height

noncomputable def Header.types (h : Header D) (ok : h.OK) :=
  typing h.params h.varCount h.height ok.2.2

def tests : F (Fin 2) 5 :=
  slots columns.code ![0,1,2] ⊓ (slots shapeF ![2] ⊓ slots typesF ![3,4])

def raw : F Empty 7 :=
  BoundedFormula.relabel (Sum.inr : Fin 2 → Empty ⊕ Fin 2) tests

def fields (w : Fin 7 → NatIn D) : Header D :=
  ⟨⟨w 0,w 1,w 2,w 3,w 4⟩,w 5,w 6⟩

theorem raw_iff (w : Fin 7 → NatIn D) :
    raw.Realize Empty.elim w ↔ (fields w).OK := by
  rw [raw,BoundedFormula.realize_relabel]
  have e : Sum.elim (Empty.elim : Empty → NatIn D) (w ∘ Fin.castAdd 5) ∘
      (Sum.inr : Fin 2 → Empty ⊕ Fin 2) = ![w 0,w 1] := by
    funext i
    fin_cases i <;> rfl
  rw [e,tests,BoundedFormula.realize_inf,BoundedFormula.realize_inf,
    Columns.pick3,Columns.pick1,Columns.pick2,Columns.code_refutation,
    shape_iff _ (w 2) (w 3),types_iff] <;> rfl

def packetTerm : lang.Term (Fin 7) :=
  Rows.pairT (Rows.packT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
    (Rows.pairT (.var 5) (.var 6))

def packet : F Empty 8 :=
  ((varT 0).bdEqual (packetTerm.relabel (fun i => Sum.inr i.succ))) ⊓
    slots raw ![1,2,3,4,5,6,7]

def checked : Predicate := packet.ex.ex.ex.ex.ex.ex.ex

noncomputable def Header.number (h : Header D) : NatIn D :=
  packetTerm.realize ![h.rows.a,h.rows.b,h.rows.last,h.rows.width,h.rows.bot,h.varCount,h.height]

def selected (w : Fin 8 → NatIn D) : Header D :=
  ⟨⟨w 1,w 2,w 3,w 4,w 5⟩,w 6,w 7⟩

theorem packet_iff (w : Fin 8 → NatIn D) :
    packet.Realize Empty.elim w ↔ w 0 = (selected w).number ∧ (selected w).OK := by
  rw [packet,BoundedFormula.realize_inf,BoundedFormula.realize_bdEqual,
    Term.realize_relabel,Columns.slots_iff,raw_iff]
  have ep : Sum.elim (Empty.elim : Empty → NatIn D) w ∘ (fun i : Fin 7 => Sum.inr i.succ) =
      ![w 1,w 2,w 3,w 4,w 5,w 6,w 7] := by
    funext i
    fin_cases i <;> rfl
  rw [ep] <;> rfl

theorem checked_iff (p : NatIn D) :
    predHolds D checked p ↔ ∃ h : Header D, p = h.number ∧ h.OK := by
  simp only [predHolds,checked,BoundedFormula.realize_ex,packet_iff]
  constructor
  · rintro ⟨a,b,l,w,f,m,k,he,ht⟩
    exact ⟨⟨⟨a,b,l,w,f⟩,m,k⟩,he,ht⟩
  · rintro ⟨h,he,ht⟩
    exact ⟨h.rows.a,h.rows.b,h.rows.last,h.rows.width,h.rows.bot,
      h.varCount,h.height,he,ht⟩

def Stable (p : NatIn D) (h : Header D) : Prop :=
  ∀ (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y),
    (NatIn.shift D j hj).act p = p →
    h.rows.Fixed (NatIn.shift D j hj).act ∧
      (NatIn.shift D j hj).act h.varCount = h.varCount ∧
      (NatIn.shift D j hj).act h.height = h.height

theorem select_header (p : NatIn D) (hp : predHolds D checked p) :
    ∃ h : Header D, (p = h.number ∧ h.OK) ∧ Stable p h := by
  have st : Rows.Stable p ![p] := by
    intro j hj fix
    funext i
    fin_cases i
    exact fix
  obtain ⟨a,ha,sa⟩ := Rows.stable_snoc p ![p] st packet.ex.ex.ex.ex.ex.ex hp
  obtain ⟨b,hb,sb⟩ := Rows.stable_snoc p _ sa packet.ex.ex.ex.ex.ex ha
  obtain ⟨l,hl,sl⟩ := Rows.stable_snoc p _ sb packet.ex.ex.ex.ex hb
  obtain ⟨w,hw,sw⟩ := Rows.stable_snoc p _ sl packet.ex.ex.ex hl
  obtain ⟨f,hf,sf⟩ := Rows.stable_snoc p _ sw packet.ex.ex hw
  obtain ⟨m,hm,sm⟩ := Rows.stable_snoc p _ sf packet.ex hf
  obtain ⟨k,hk,sk⟩ := Rows.stable_snoc p _ sm packet hm
  refine ⟨⟨⟨a,b,l,w,f⟩,m,k⟩,(packet_iff _).mp hk,?_⟩
  intro j hj fixed
  have coords := sk j hj fixed
  exact ⟨⟨congrFun coords 1,congrFun coords 2,congrFun coords 3,
    congrFun coords 4,congrFun coords 5⟩,congrFun coords 6,congrFun coords 7⟩

noncomputable def header (D : BM) (p : NatIn D) : Header D := by
  classical
  exact if hp : predHolds D checked p then Classical.choose (select_header p hp)
    else ⟨⟨p,p,p,p,p⟩,p,p⟩

theorem header_spec (D : BM) (p : NatIn D) (hp : predHolds D checked p) :
    (p = (header D p).number ∧ (header D p).OK) ∧ Stable p (header D p) := by
  classical
  unfold header
  rw [dif_pos hp]
  exact Classical.choose_spec (select_header p hp)

theorem header_ok (D : BM) (p : NatIn D) (hp : predHolds D checked p) :
    (header D p).OK := (header_spec D p hp).1.2

noncomputable def decode (D : BM) (p : NatIn D) : ProofTrace D := (header D p).trace

theorem decode_ok (D : BM) (p : NatIn D) (hp : predHolds D checked p) :
    (decode D p).IsRefutation := (header_ok D p hp).1

/-! ## Interface to the fragment theorem

The selected data already determine the typing, both atomic label sets,
the syntactic uniqueness proof, and all child bounds. The two outstanding
arguments concern actual axiom instances and uniform readings of raised
sentences. -/

structure Remaining (c : Chain D) (h : Header D) (ok : h.OK) where
  test : Test c
  baseReading : ∀ (i : NatIn D) (T : c.Segment i h.height)
    (A : Assignments T (h.types ok)) (B : Atoms A (equalLabels h.params) (memLabels h.params))
    (S : h.trace.TruthTable A.domain B.table A.update),
    ∀ f : NatIn D, MemB D f.val h.trace.baseSet → ∀ ρ, MemB D ρ A.domain →
      ∃ P : Prop, Chain.AxiomCase T P ∧ (entry S.sat f.val ρ ↔ P)
  read : ∀ (i : NatIn D) (T : c.Segment i h.height)
    (A : Assignments T (h.types ok)) (B : Atoms A (equalLabels h.params) (memLabels h.params))
    (S : h.trace.TruthTable A.domain B.table A.update),
    ∀ k a b, k < h.trace.width → h.trace.instanceAt k a b → ∀ ρ, MemB D ρ A.domain →
      (entry S.sat a.val ρ ↔ test.atLevel i k) ∧
      (entry S.sat b.val ρ ↔ test.atLevel ((NatIn.clock D).next i) k)

noncomputable def fragment {c : Chain D} {h : Header D} {ok : h.OK}
    (r : Remaining c h ok) : Fragment c h.trace where
  height := h.height
  varCount := h.varCount
  types := h.types ok
  equalLabels := equalLabels h.params
  memLabels := memLabels h.params
  test := r.test
  wellFormed := fun i T A B => wellFormed (c := c) (s := i) (T := T) (A := A) ok.2.1 B
  baseReading := r.baseReading
  read := r.read

theorem readings (D : BM) (c : Chain D) (p : NatIn D) (hp : predHolds D checked p)
    (r : Remaining c (header D p) (header_ok D p hp)) :
    Nonempty (Fragment c (decode D p)) := ⟨fragment r⟩

/-- The shape check alone cannot justify the base labels. This implication
is applied only after validating the labels of the candidate proof. -/
theorem no_accepted_reading (D : BM) (c : Chain D) (p : NatIn D)
    (hp : predHolds D checked p) (r : Remaining c (header D p) (header_ok D p hp)) : False :=
  (fragment r).no_refutation (decode_ok D p hp)

/-! ## Adding the syntactic verification of axiom and ambiguity claims

A supplementary formula Q uses the same seven coordinates as the packet.
The conjunction is formed inside the seven existential quantifiers. This
ensures that a witness for Q cannot use a different table or context from
the one used in the line and constructor checks. -/

def Header.coords (h : Header D) : Fin 7 → NatIn D :=
  ![h.rows.a,h.rows.b,h.rows.last,h.rows.width,h.rows.bot,h.varCount,h.height]

def Header.Fixed (h : Header D) (u : NatIn D → NatIn D) : Prop :=
  h.rows.Fixed u ∧ u h.varCount = h.varCount ∧ u h.height = h.height

variable (Q : lang.BoundedFormula Empty 7)

def validatedBody : F Empty 8 := packet ⊓ slots Q ![1,2,3,4,5,6,7]

def validated : Predicate := (validatedBody Q).ex.ex.ex.ex.ex.ex.ex

theorem validatedBody_iff (w : Fin 8 → NatIn D) :
    (validatedBody Q).Realize Empty.elim w ↔
      (w 0 = (selected w).number ∧ (selected w).OK) ∧
        Q.Realize Empty.elim (selected w).coords := by
  rw [validatedBody,BoundedFormula.realize_inf,packet_iff,Columns.slots_iff]
  have eq : w ∘ ![(1 : Fin 8),2,3,4,5,6,7] = (selected w).coords := by
    funext i
    fin_cases i <;> rfl
  rw [eq]

theorem validated_iff (p : NatIn D) :
    predHolds D (validated Q) p ↔
      ∃ h : Header D, (p = h.number ∧ h.OK) ∧ Q.Realize Empty.elim h.coords := by
  simp only [predHolds,validated,BoundedFormula.realize_ex,validatedBody_iff]
  constructor
  · rintro ⟨a,b,l,w,f,m,k,h,hq⟩
    exact ⟨⟨⟨a,b,l,w,f⟩,m,k⟩,h,hq⟩
  · rintro ⟨h,ok,hq⟩
    exact ⟨h.rows.a,h.rows.b,h.rows.last,h.rows.width,h.rows.bot,
      h.varCount,h.height,ok,hq⟩

theorem validated_shape (p : NatIn D) (hp : predHolds D (validated Q) p) :
    predHolds D checked p := by
  obtain ⟨h,ok,_⟩ := (validated_iff Q p).mp hp
  exact (checked_iff p).mpr ⟨h,ok⟩

theorem select_validated (p : NatIn D) (hp : predHolds D (validated Q) p) :
    ∃ h : Header D, ((p = h.number ∧ h.OK) ∧ Q.Realize Empty.elim h.coords) ∧
      Stable p h := by
  have st : Rows.Stable p ![p] := by
    intro j hj fix
    funext i
    fin_cases i
    exact fix
  let bdy := validatedBody Q
  obtain ⟨a,ha,sa⟩ := Rows.stable_snoc p ![p] st bdy.ex.ex.ex.ex.ex.ex hp
  obtain ⟨b,hb,sb⟩ := Rows.stable_snoc p _ sa bdy.ex.ex.ex.ex.ex ha
  obtain ⟨l,hl,sl⟩ := Rows.stable_snoc p _ sb bdy.ex.ex.ex.ex hb
  obtain ⟨w,hw,sw⟩ := Rows.stable_snoc p _ sl bdy.ex.ex.ex hl
  obtain ⟨f,hf,sf⟩ := Rows.stable_snoc p _ sw bdy.ex.ex hw
  obtain ⟨m,hm,sm⟩ := Rows.stable_snoc p _ sf bdy.ex hf
  obtain ⟨k,hk,sk⟩ := Rows.stable_snoc p _ sm bdy hm
  refine ⟨⟨⟨a,b,l,w,f⟩,m,k⟩,(validatedBody_iff Q _).mp hk,?_⟩
  intro j hj fixed
  have coords := sk j hj fixed
  exact ⟨⟨congrFun coords 1,congrFun coords 2,congrFun coords 3,
    congrFun coords 4,congrFun coords 5⟩,congrFun coords 6,congrFun coords 7⟩

noncomputable def checkedHeader (D : BM) (p : NatIn D) : Header D := by
  classical
  exact if hp : predHolds D (validated Q) p then Classical.choose (select_validated Q p hp)
    else ⟨⟨p,p,p,p,p⟩,p,p⟩

theorem checkedHeader_spec (D : BM) (p : NatIn D) (hp : predHolds D (validated Q) p) :
    ((p = (checkedHeader Q D p).number ∧ (checkedHeader Q D p).OK) ∧
      Q.Realize Empty.elim (checkedHeader Q D p).coords) ∧ Stable p (checkedHeader Q D p) := by
  classical
  unfold checkedHeader
  rw [dif_pos hp]
  exact Classical.choose_spec (select_validated Q p hp)

noncomputable def checkedTrace (D : BM) (p : NatIn D) : ProofTrace D :=
  (checkedHeader Q D p).trace

theorem validated_derivation (D : BM) (p : NatIn D) (hp : predHolds D (validated Q) p) :
    (checkedTrace Q D p).IsRefutation := (checkedHeader_spec Q D p hp).1.1.2.1

def Laws : Prop :=
  ∀ (D : BM) (c : Chain D) (h : Header D) (ok : h.OK),
    Q.Realize Empty.elim h.coords → h.Fixed c.J.act → Nonempty (Remaining c h ok)

theorem validated_readings (laws : Laws Q) (D : BM) (c : Chain D)
    (p : NatIn D) (hp : predHolds D (validated Q) p) (fixed : c.J.act p = p) :
    Nonempty (Fragment c (checkedTrace Q D p)) := by
  obtain ⟨⟨⟨_,ok⟩,hq⟩,stable⟩ := checkedHeader_spec Q D p hp
  obtain ⟨r⟩ := laws D c _ ok hq (stable c.j c.auto fixed)
  exact ⟨fragment r⟩

/-- Assemble the original reduction from the remaining two types of
proof: the syntactic checks on the selected table, and the PA proof of
the Specker implication. -/
noncomputable def reduction (laws : Laws Q) {nf : Predicate}
    (correct : (∃ p : ℕ, standard nf p) ↔ Ground.Derivation StrictHomogeneity.WeakBoffa.NFTheory [])
    (sp : SpeckerStep nf (validated Q)) : Reduction nf (validated Q) where
  standardNF := correct
  specker := sp
  decode := checkedTrace Q
  derivation := validated_derivation Q
  readings := validated_readings Q laws

end BoffaF.Obstruction.PA.Shape
