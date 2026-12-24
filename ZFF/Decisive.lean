import ZFF.Site
import ZFF.Theory
import ZFF.Hull

/-!
The quotient at a decisive condition. Tasks both decide a formula
and provide a witness whenever its existential closure holds.
-/
namespace ZFF.Force

structure BV (P : Type) [Site P] (A : Type 1) where
  build ::
  eqv : A → A → Truth P
  mem : A → A → Truth P
  refl : ∀ p x, eqv x x p
  symm : ∀ p x y, eqv x y p → eqv y x p
  trans : ∀ p x y z, eqv x y p → eqv y z p → eqv x z p
  mem_congr : ∀ p x y z w, eqv x y p → eqv z w p → mem x z p → mem y w p

namespace BV
variable {P : Type} [Site P] {A : Type 1} (B : BV P A)

def equiv (q : P) (C : A → Prop) : Setoid (Subtype C) :=
  ⟨fun x y => B.eqv x.val y.val q,
    ⟨fun x => B.refl q x.val, fun h => B.symm q _ _ h, fun h k => B.trans q _ _ _ h k⟩⟩

def Model (q : P) (C : A → Prop) : Type 1 := Quotient (B.equiv q C)

def mk (q : P) (C : A → Prop) (x : Subtype C) : B.Model q C :=
  Quotient.mk (B.equiv q C) x

theorem eq_mk (q : P) (C : A → Prop) (x y : Subtype C) :
    B.mk q C x = B.mk q C y ↔ B.eqv x.val y.val q :=
  ⟨fun e => Quotient.exact e, fun e => Quotient.sound e⟩

theorem mk_surj (q : P) (C : A → Prop) : Function.Surjective (B.mk q C) := by
  intro x
  exact Quotient.exists_rep x

def base (q : P) (C : A → Prop) : Base (B.Model q C) where
  mem x y := Quotient.lift₂ (s₁ := B.equiv q C) (s₂ := B.equiv q C)
    (fun a b => B.mem a.val b.val q) (by
      intro x z y w hx hz
      exact propext ⟨B.mem_congr q _ _ _ _ hx hz,
        B.mem_congr q _ _ _ _ (B.symm q _ _ hx) (B.symm q _ _ hz)⟩) x y

theorem mem_mk (q : P) (C : A → Prop) (x y : Subtype C) :
    (B.base q C).mem (B.mk q C x) (B.mk q C y) ↔ B.mem x.val y.val q := Iff.rfl


def eval : Hull.Expr → List A → Truth P
  | .mem i j, l =>
    match l[i]?, l[j]? with
    | some x, some y => B.mem x y
    | _, _ => Truth.const P False
  | .eq i j, l =>
    match l[i]?, l[j]? with
    | some x, some y => B.eqv x y
    | none, none => Truth.const P True
    | _, _ => Truth.const P False
  | .neg e, l => (eval e l).neg
  | .and e d, l => (eval e l).and (eval d l)
  | .ex e, l => Truth.ex (fun x => eval e (x :: l))

def task (n : Nat) (l : List A) (q : P) (a : A) : Prop :=
  ∀ e : Hull.Expr, e.code = n →
    (B.eval e l q ∨ (B.eval e l).neg q) ∧
    (B.eval e (a :: l) q ∨ (B.eval (.ex e) l).neg q)

theorem task_mono {n : Nat} {l : List A} {p q : P} {a : A}
    (h : q ≤ p) (ht : B.task n l p a) : B.task n l q a := by
  intro e he
  obtain ⟨u,v⟩ := ht e he
  exact ⟨u.imp ((B.eval e l).mono h) ((B.eval e l).neg.mono h),
    v.imp ((B.eval e (a :: l)).mono h) ((B.eval (.ex e) l).neg.mono h)⟩

theorem task_dense (ha : Nonempty A) (n : Nat) (l : List A) (p : P) :
    ∃ q, q ≤ p ∧ ∃ a, B.task n l q a := by
  obtain ⟨a⟩ := ha
  by_cases h : ∃ e : Hull.Expr, e.code = n
  · obtain ⟨e,rfl⟩ := h
    obtain ⟨q,hq,hdec⟩ := (B.eval e l).decide p
    obtain ⟨r,hr,hw⟩ := (B.eval (.ex e) l).decide q
    rcases hw with w|w
    · obtain ⟨s,hs,b,hb⟩ := w r (Site.refl r)
      refine ⟨s,Site.trans hs (Site.trans hr hq),b,?_⟩
      intro d hd
      obtain rfl := Hull.Expr.inj hd
      exact ⟨hdec.imp ((B.eval _ l).mono (Site.trans hs hr))
        ((B.eval _ l).neg.mono (Site.trans hs hr)),.inl hb⟩
    · refine ⟨r,Site.trans hr hq,a,?_⟩
      intro d hd
      obtain rfl := Hull.Expr.inj hd
      exact ⟨hdec.imp ((B.eval _ l).mono hr) ((B.eval _ l).neg.mono hr),.inr w⟩
  · exact ⟨p,Site.refl p,a,fun e he => False.elim (h ⟨e,he⟩)⟩

def Good (q : P) (C : A → Prop) : Prop :=
  ∀ n l, (∀ x ∈ l, C x) → ∃ a, C a ∧ B.task n l q a

namespace Good
variable {B} {q : P} {C : A → Prop} (h : B.Good q C)
include h

theorem decide (e : Hull.Expr) (l : List A) (hl : ∀ x ∈ l, C x) :
    B.eval e l q ∨ (B.eval e l).neg q := by
  obtain ⟨a,_,ha⟩ := h e.code l hl
  exact (ha e rfl).1

theorem witness (e : Hull.Expr) (l : List A) (hl : ∀ x ∈ l, C x)
    (he : B.eval (.ex e) l q) : ∃ x : Subtype C, B.eval e (x.val :: l) q := by
  obtain ⟨a,ha,ht⟩ := h e.code l hl
  rcases (ht e rfl).2 with u|u
  · exact ⟨⟨a,ha⟩,u⟩
  · exact False.elim (u q (Site.refl q) he)

theorem decide_mem (x y : Subtype C) :
    B.mem x.val y.val q ∨ (B.mem x.val y.val).neg q := by
  have t := h.decide (.mem 0 1) [x.val,y.val] (by simp [x.property,y.property])
  exact t

theorem decide_eq (x y : Subtype C) :
    B.eqv x.val y.val q ∨ (B.eqv x.val y.val).neg q := by
  have t := h.decide (.eq 0 1) [x.val,y.val] (by simp [x.property,y.property])
  exact t

theorem truth (e : Hull.Expr) (l : List (Subtype C)) :
    e.eval (B.base q C) (l.map (B.mk q C)) ↔ B.eval e (l.map Subtype.val) q := by
  have valid (xs : List (Subtype C)) : ∀ x ∈ xs.map Subtype.val, C x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
    exact y.property
  induction e generalizing l with
  | mem i j =>
    cases he : l[i]? <;> cases hf : l[j]? <;>
      simp [Hull.Expr.eval,eval,List.getElem?_map,he,hf,Truth.const,mem_mk]
  | eq i j =>
    cases he : l[i]? <;> cases hf : l[j]? <;>
      simp [Hull.Expr.eval,eval,List.getElem?_map,he,hf,Truth.const,eq_mk]
  | neg e ih =>
    refine (not_congr (ih l)).trans ?_
    constructor
    · intro hn
      exact (h.decide e _ (valid l)).resolve_left hn
    · exact fun ht he => ht q (Site.refl q) he
  | and e d ih jh =>
    exact and_congr (ih l) (jh l)
  | ex e ih =>
    rw [Hull.Expr.eval]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨a,rfl⟩ := B.mk_surj q C x
      exact Truth.intro_ex (s := fun b => B.eval e (b :: l.map Subtype.val))
        a.val ((ih (a :: l)).mp hx)
    · intro he
      obtain ⟨x,hx⟩ := h.witness e _ (valid l) he
      exact ⟨B.mk q C x,(ih (x :: l)).mpr hx⟩

end Good
end BV
end ZFF.Force
