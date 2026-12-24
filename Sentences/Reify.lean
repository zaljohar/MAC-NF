import Consistency
import TransferTests

/-!
# From truth in every model to a finite formal proof

`Rp P` says that the property P, given uniformly for all structures (M,E), is
expressed by one formula of the language of set theory. If a sentence holds in
every model of a theory T, completeness gives a finite refutation of T together
with the negation of that sentence.
-/

namespace Sentences
open FirstOrder Language StrictHomogeneity

/-- P is expressed by one formula, the same in all structures. -/
def Rp (n : ℕ) (P : ∀ M : Type, (M → M → Prop) → (Fin n → M) → Prop) : Prop :=
  ∃ φ : Fml Empty n, ∀ M E v, φ.eval E Empty.elim v ↔ P M E v

namespace Rp
variable {n : ℕ} {P Q : ∀ M : Type, (M → M → Prop) → (Fin n → M) → Prop}

theorem congr (h : Rp n P) (e : ∀ M E v, Q M E v ↔ P M E v) : Rp n Q := by
  obtain ⟨φ, k⟩ := h; exact ⟨φ, fun M E v => (k M E v).trans (e M E v).symm⟩
theorem mem (i j : Fin n) : Rp n fun _ E v => E (v i) (v j) :=
  ⟨.mem (.var i) (.var j), fun _ _ _ => Iff.rfl⟩
theorem eq (i j : Fin n) : Rp n fun _ _ v => v i = v j :=
  ⟨.equal (.var i) (.var j), fun _ _ _ => Iff.rfl⟩
theorem imp (h : Rp n P) (k : Rp n Q) : Rp n fun M E v => P M E v → Q M E v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, k⟩ := k
  exact ⟨.imp φ ψ, fun M E v => imp_congr (h M E v) (k M E v)⟩
theorem bot : Rp n fun _ _ _ => False := ⟨.bot, fun _ _ _ => Iff.rfl⟩
theorem not (h : Rp n P) : Rp n fun M E v => ¬ P M E v := h.imp bot
theorem and (h : Rp n P) (k : Rp n Q) : Rp n fun M E v => P M E v ∧ Q M E v :=
  (h.imp k.not).not.congr fun M E v => by tauto
theorem or (h : Rp n P) (k : Rp n Q) : Rp n fun M E v => P M E v ∨ Q M E v :=
  (h.not.imp k).congr fun M E v => by tauto
theorem iff (h : Rp n P) (k : Rp n Q) : Rp n fun M E v => (P M E v ↔ Q M E v) :=
  ((h.imp k).and (k.imp h)).congr fun _ _ _ => iff_iff_implies_and_implies
theorem all {R : ∀ M : Type, (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : Rp (n+1) fun M E w => R M E (fun i => w i.castSucc) (w (Fin.last n))) :
    Rp n fun M E v => ∀ x, R M E v x := by
  obtain ⟨φ, h⟩ := h
  refine ⟨.all φ, fun M E v => forall_congr' fun x => (h M E _).trans (iff_of_eq ?_)⟩
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
theorem ex {R : ∀ M : Type, (M → M → Prop) → (Fin n → M) → M → Prop}
    (h : Rp (n+1) fun M E w => R M E (fun i => w i.castSucc) (w (Fin.last n))) :
    Rp n fun M E v => ∃ x, R M E v x :=
  (all (R := fun M E v x => ¬ R M E v x) h.not).not.congr fun M E v => by simp

theorem rename {m : ℕ} {P : ∀ M : Type, (M → M → Prop) → (Fin m → M) → Prop} (h : Rp m P)
    (s : Fin m → Fin n) : Rp n fun M E v => P M E fun i => v (s i) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ.rename s, fun M E v => (Fml.eval_rename ..).trans (h M E _)⟩

section
variable {n : ℕ}
theorem a1 {R : ∀ M : Type, (M → M → Prop) → M → Prop}
    (h : Rp 1 fun M E v => R M E (v 0)) (a : Fin n) :
    Rp n fun M E v => R M E (v a) := h.rename ![a]
theorem a2 {R : ∀ M : Type, (M → M → Prop) → M → M → Prop}
    (h : Rp 2 fun M E v => R M E (v 0) (v 1)) (a b : Fin n) :
    Rp n fun M E v => R M E (v a) (v b) := h.rename ![a,b]
theorem a3 {R : ∀ M : Type, (M → M → Prop) → M → M → M → Prop}
    (h : Rp 3 fun M E v => R M E (v 0) (v 1) (v 2)) (a b c : Fin n) :
    Rp n fun M E v => R M E (v a) (v b) (v c) := h.rename ![a,b,c]
theorem a4 {R : ∀ M : Type, (M → M → Prop) → M → M → M → M → Prop}
    (h : Rp 4 fun M E v => R M E (v 0) (v 1) (v 2) (v 3)) (a b c d : Fin n) :
    Rp n fun M E v => R M E (v a) (v b) (v c) (v d) := h.rename ![a,b,c,d]
theorem a5 {R : ∀ M : Type, (M → M → Prop) → M → M → M → M → M → Prop}
    (h : Rp 5 fun M E v => R M E (v 0) (v 1) (v 2) (v 3) (v 4)) (a b c d e : Fin n) :
    Rp n fun M E v => R M E (v a) (v b) (v c) (v d) (v e) := h.rename ![a,b,c,d,e]
end
end Rp

/-- One step for the logical signs. -/
macro "rp1" : tactic => `(tactic| first
  | apply Rp.mem | apply Rp.eq | apply Rp.bot | apply Rp.and | apply Rp.or | apply Rp.iff
  | apply Rp.not | apply Rp.ex | apply Rp.imp | apply Rp.all)

/-- Write a property as a formula. Further rules may be supplied. -/
syntax "rp" (" [" term,* "]")? : tactic
macro_rules
  | `(tactic| rp) => `(tactic| repeat' rp1)
  | `(tactic| rp [$ts,*]) => do
    let mut t ← `(tactic| rp1)
    for r in ts.getElems.reverse do t ← `(tactic| first | apply $r | $t:tactic)
    `(tactic| repeat' $t:tactic)

/-- A sentence of the language of set theory, given by its meaning. -/
def Says (σ : Fml Empty 0) (P : ∀ M : Type, (M → M → Prop) → Prop) : Prop :=
  ∀ M E, σ.eval E Empty.elim Fin.elim0 ↔ P M E

theorem sentence {P : ∀ M : Type, (M → M → Prop) → Prop} (h : Rp 0 fun M E _ => P M E) :
    ∃ σ, Says σ P := by obtain ⟨φ, h⟩ := h; exact ⟨φ, fun M E => h M E _⟩

/-- T proves σ: there is a finite refutation of T with the negation of σ. -/
def Proves (T : WeakBoffa.NFLanguage.Theory) (σ : Fml Empty 0) : Prop :=
  Ground.Derivation (T ∪ {WeakBoffa.nfFormula σ.neg}) []

theorem proves_of_true {T : WeakBoffa.NFLanguage.Theory} {σ : Fml Empty 0}
    (h : ∀ (D : Type) [WeakBoffa.NFLanguage.Structure D] [Nonempty D], D ⊨ T →
      σ.eval (SemanticTests.R D) Empty.elim Fin.elim0) : Proves T σ := by
  letI : Countable WeakBoffa.NFLanguage.Symbols := MacLane.target_countable
  by_contra c
  obtain ⟨D⟩ := Ground.completeness c
  have hD : D ⊨ T ∪ {WeakBoffa.nfFormula σ.neg} := inferInstance
  obtain ⟨h1, h2⟩ := Theory.model_union_iff.mp hD
  have := (SemanticTests.sentence D σ.neg).mp ((Theory.model_singleton_iff).mp h2)
  exact this (h D h1)
end Sentences
