import ZFF.Symmetry
import ZFF.Congruence

/-!
# Turning a predicate with a small set of representatives into a name

The range of a predicate can have many names per element. It suffices
that below each condition forcing membership it is dense to obtain
forced equality with one item in a small list. The index type is in
Type 0, whereas all hereditarily symmetric names form a Type 1.
-/

namespace ZFF.Force.System
variable {P : Type} [Site P] (S : System P)

abbrev Respects (φ : S.HS → Truth P) : Prop :=
  ∀ p x y, S.bv.eqv x y p → φ x p → φ y p

abbrev InvariantPred (φ : S.HS → Truth P) : Prop :=
  S.often (fun g => ∀ p x, φ (S.move g x) ((S.shift g).f p) ↔ φ x p)

variable {I : Type}

abbrev Bounds (φ : S.HS → Truth P) (k : I → S.HS) : Prop :=
  ∀ p x, φ x p → Dense p (fun r => ∃ i, S.bv.eqv x (k i) r)

abbrev Codes (k : I → S.HS) :=
  {f : I → P → Prop // S.invariant (fun j : Σ i, {p // f i p} => j.2.val)
    (fun j => k j.1)}

def decode (k : I → S.HS) (f : S.Codes k) :=
  S.gather (fun j : Σ i, {p // f.val i p} => j.2.val) (fun j => k j.1) f.property

/-- The predicate is coded only on the small index type times the site. -/
theorem realize_code (φ : S.HS → Truth P) (congr : S.Respects φ)
    (sym : S.InvariantPred φ) (k : I → S.HS) (small : S.Bounds φ k) :
    ∃ f : S.Codes k, ∀ p x, S.bv.mem x (S.decode k f) p ↔ φ x p := by
  let bits (i : I) (p : P) := φ (k i) p
  let J := Σ i, {p // bits i p}
  let c (j : J) := j.2.val
  let u (j : J) := k j.1
  have read (p : P) (x : S.HS) : S.hit c u p x ↔ φ x p := by
    constructor
    · intro h
      apply (φ x).reg
      intro q hq
      obtain ⟨r,hr,j,hc,e⟩ := h q hq
      exact ⟨r,hr,congr r _ _ (S.bv.symm r _ _ e)
        ((φ (u j)).mono hc j.2.property)⟩
    · intro h q hq
      obtain ⟨r,hr,i,e⟩ := small p x h q hq
      have hi := congr r _ _ e ((φ x).mono (Site.trans hr hq) h)
      exact ⟨r,hr,⟨i, r, hi⟩,Site.refl r,e⟩
  have inv : S.invariant c u :=
    S.upward sym (fun g hg p x =>
      (read p x).trans ((hg p x).symm.trans (read _ _).symm))
  exact ⟨⟨bits, inv⟩,read⟩

theorem realize (φ : S.HS → Truth P) (congr : S.Respects φ)
    (sym : S.InvariantPred φ) (k : I → S.HS) (small : S.Bounds φ k) :
    ∃ b : S.HS, ∀ p x, S.bv.mem x b p ↔ φ x p := by
  obtain ⟨f, hf⟩ := S.realize_code φ congr sym k small
  exact ⟨S.decode k f, hf⟩

theorem intro_set {φ : S.HS → Truth P} (b : S.HS)
    (h : ∀ p x, S.bv.mem x b p ↔ φ x p) :
    (Truth.ex fun a => Truth.all fun x => (S.bv.mem x a).iff (φ x)) Site.top :=
  Truth.intro_ex b fun x =>
    ⟨fun q _ => (h q x).mp,fun q _ => (h q x).mpr⟩

theorem bounds_kids (a : S.HS) {φ : S.HS → Truth P}
    (h : ∀ p x, φ x p → S.bv.mem x a p) : S.Bounds φ (S.kid a) := by
  intro p x hx q hq
  obtain ⟨r,hr,i,_,e⟩ := Name.mem_iff.mp (h p x hx) q hq
  exact ⟨r,hr,i,e⟩

theorem mem_pred (a : S.HS) : S.InvariantPred (fun x => S.bv.mem x a) := by
  apply S.upward (S.support a)
  intro g h p x
  exact ((S.bv.mem_same (S.bv.refl _ _) (h _)).at_self.symm).trans (S.mem_move g x a p)

end ZFF.Force.System
