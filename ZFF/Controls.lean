import ZFF.Calculus

/-!
# Negative checks for the external graph

The contradiction needs neither Choice nor any of U, UC or UIRS.
The graph nonrepresentation result even permits junk outside
the rectangle S × P(S), and permits arbitrary set parameters.
-/

namespace ZFF
universe u
variable {M : Type u} {B : Base M} {S : M} {F : M → M → Prop}

/-- The predicate whose separation on S gives the forbidden diagonal. -/
def Anti (B : Base M) (F : M → M → Prop) (x : M) : Prop :=
  ¬ ∃ y, F x y ∧ B.mem x y

theorem Models.no_diagonal (h : Models B S F) :
    ¬ ∃ d, ∀ x, B.mem x d ↔ B.mem x S ∧ Anti B F x := by
  rintro ⟨d, hd⟩
  have sub : Sub B d S := fun x hx => ((hd x).mp hx).1
  obtain ⟨x, hxd⟩ := h.Surj d sub
  have hx := (h.D x).mp ⟨d, hxd⟩
  have out : ¬ B.mem x d := fun e => ((hd x).mp e).2 ⟨d, hxd, e⟩
  apply out
  apply (hd x).mpr
  refine ⟨hx, ?_⟩
  rintro ⟨y, hxy, hy⟩
  have ey : y = d := (h.I x y x d hxy hxd).mp rfl
  exact out (ey ▸ hy)

theorem Models.no_definable_diagonal (h : Models B S F) :
    ¬ Pure B 1 (fun ρ => Anti B F ρ.1) :=
  fun hp => h.no_diagonal (h.zf.sep S (Anti B F) hp)

/-- A pure formula cannot agree with F even just on the relevant rectangle. -/
theorem Models.no_definition (h : Models B S F) {R : M → M → Prop}
    (hp : Pure B 2 (fun ρ => R ρ.2.1 ρ.1)) :
    ¬ ∀ x y, B.mem x S → Sub B y S → (R x y ↔ F x y) := by
  intro agree
  obtain ⟨d, hd⟩ := h.zf.sep S
    (fun x => ¬ ∃ y, Sub B y S ∧ R x y ∧ B.mem x y)
    (.neg (.ex (.and (.sub .v0 (.param S)) (.and hp (.mem .v1 .v0)))))
  apply h.no_diagonal
  refine ⟨d, fun x => (hd x).trans ?_⟩
  constructor
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hxy, hy⟩
    have hs := h.CD x y hxy
    exact he ⟨y, hs, (agree x y hx hs).mpr hxy, hy⟩
  · rintro ⟨hx, he⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hs, hr, hy⟩
    exact he ⟨y, (agree x y hx hs).mp hr, hy⟩

/-- Membership of the Kuratowski pair {{x},{x,y}} in r. -/
def Entry (B : Base M) (r x y : M) : Prop :=
  ∃ a b p, Pair B x x a ∧ Pair B x y b ∧ Pair B a b p ∧ B.mem p r

theorem Models.no_graph (h : Models B S F) (r : M) :
    ¬ ∀ x y, B.mem x S → Sub B y S → (Entry B r x y ↔ F x y) := by
  apply h.no_definition (R := Entry B r)
  -- Context after the three existentials, newest first, is p, b, a, y, x.
  exact .ex (.ex (.ex (.and (.pair .v4 .v4 .v2)
    (.and (.pair .v4 .v3 .v1) (.and (.pair .v2 .v1 .v0) (.mem .v0 (.param r)))))))

namespace FOL

/-- The body ¬ ∃ y, F(x,y) ∧ x ∈ y with x at the free index zero. -/
def antiBody : Formula :=
  .imp (.ex (.conj (.graph (.v 1) (.v 0)) (.mem (.v 1) (.v 0)))) .bot

theorem antiBody_forbidden : ¬ antiBody.pure := fun e => e.1.1

/-- Adding this one instance of mixed-language Separation already fails. -/
theorem no_mixed_separation {w : World M} (h : Models w.B w.S w.F) (ρ : Nat → M) :
    ¬ (Sentence.sep antiBody).trueAt w ρ := fun hs => h.no_diagonal (hs w.S)

theorem no_full_separation {w : World M} (h : Models w.B w.S w.F) :
    ¬ ∀ (p : Formula) (ρ : Nat → M), (Sentence.sep p).trueAt w ρ :=
  fun hs => no_mixed_separation h (fun _ => w.S) (hs antiBody _)

/-- Even arbitrary term substitutions cannot introduce a graph atom. -/
theorem Formula.pure_sub {p : Formula} (h : p.pure) (σ : Nat → T) :
    (p.sub σ).pure := by
  induction p generalizing σ with
  | bot | eq | mem => exact True.intro
  | graph => exact False.elim h
  | conj _ _ i j | disj _ _ i j | imp _ _ i j | bi _ _ i j =>
      exact ⟨i h.1 σ, j h.2 σ⟩
  | all _ i | ex _ i => exact i h (lift σ)

/-- Recognize the shape of a candidate Separation axiom in the axiom list. -/
private def permitted : Formula → Prop
  | .all (.ex (.all (.bi _ (.conj _ p)))) => p.pure
  | _ => True

private theorem permitted_axiom {p : Formula} (ha : Axiom p) : permitted p := by
  cases ha with
  | sep φ hp => exact Formula.pure_sub hp (push (.v 0) (fun i => .v (i+3)))
  | _ => exact True.intro

theorem mixed_not_an_axiom : ¬ Axiom (Sentence.sep antiBody) := by
  intro h
  have hp := permitted_axiom h
  exact hp.1.1

/-- The number of free-variable slots used by a term or formula. -/
def T.width : T → Nat
  | .s => 0
  | .v i => i + 1

def Formula.width : Formula → Nat
  | .bot => 0
  | .eq x y | .mem x y | .graph x y => max x.width y.width
  | .conj p q | .disj p q | .imp p q | .bi p q => max p.width q.width
  | .all p | .ex p => p.width - 1

/-- Off-by-one errors that leave free variables are rejected here. -/
theorem fixed_axioms_closed :
    [Sentence.extensionality, Sentence.empty, Sentence.pairing, Sentence.union,
      Sentence.power, Sentence.infinity, Sentence.foundation, Sentence.domain,
      Sentence.codomain, Sentence.injectivity, Sentence.surjectivity,
      Sentence.imageUnion, Sentence.composition, Sentence.intersection].all
      (fun p => p.width == 0) = true := by decide

end FOL
end ZFF
