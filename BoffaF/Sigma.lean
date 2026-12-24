import BoffaF.Interpret
import Mathlib.ModelTheory.Complexity

/-!
# Standard witnesses and the arithmetic embedding

The embedding preserves standard existential witnesses. No converse is
asserted. Its image need not contain a nonstandard model's least proof.
-/

namespace BoffaF.Obstruction.PA
open FirstOrder Language NatIn

instance stdArithmetic : lang.Structure ℕ where
  funMap := fun f => by
    cases f with
    | zero => exact fun _ => 0
    | succ => exact fun v => Nat.succ (v 0)
    | plus => exact fun v => v 0 + v 1
    | times => exact fun v => v 0 * v 1
  RelMap := fun r => Empty.elim r

def standard (p : Predicate) (n : ℕ) : Prop := p.Realize Empty.elim ![n]

/-- An existential prefix, possibly empty, followed by a quantifier-free matrix. -/
abbrev Sigma (p : Predicate) : Prop := BoundedFormula.IsExistential p

noncomputable def numeral (D : BM) : ℕ → NatIn D
  | 0 => (clock D).zero
  | n+1 => (clock D).next (numeral D n)

theorem numeral_add (D : BM) (x y : ℕ) :
    numeral D (x + y) = (addition D).run (numeral D x) (numeral D y) := by
  induction y with
  | zero =>
    rw [Nat.add_zero,numeral,(addition D).run_zero] <;> rfl
  | succ y ih =>
    rw [Nat.add_succ,numeral,numeral,(addition D).run_next,ih] <;> rfl

theorem numeral_mul (D : BM) (x y : ℕ) :
    numeral D (x * y) = (multiplication D).run (numeral D x) (numeral D y) := by
  induction y with
  | zero =>
    rw [Nat.mul_zero,numeral,(multiplication D).run_zero] <;> rfl
  | succ y ih =>
    rw [Nat.mul_succ,numeral_add,ih,numeral,(multiplication D).run_next] <;> rfl

theorem numeral_injective (D : BM) : Function.Injective (numeral D) := by
  have h : StrictMono (numeral D) := strictMono_nat_of_lt_succ fun n => by
    rw [numeral]
    exact (clock D).advance _
  exact h.injective

noncomputable def inclusion (D : BM) : ℕ ↪[lang] NatIn D where
  toEmbedding := ⟨numeral D, numeral_injective D⟩
  map_fun' := by
    intro k f v
    cases f with
    | zero => rfl
    | succ => rfl
    | plus => exact numeral_add D (v 0) (v 1)
    | times => exact numeral_mul D (v 0) (v 1)
  map_rel' := by
    intro k r
    exact Empty.elim r

theorem upward (D : BM) (p : Predicate) (h : Sigma p) (n : ℕ) :
    standard p n → predHolds D p (numeral D n) := by
  intro hp
  have he : (⇑(inclusion D) ∘ (Empty.elim : Empty → ℕ)) = Empty.elim :=
    Subsingleton.elim _ _
  have hn : (⇑(inclusion D) ∘ ![n]) = ![numeral D n] := by
    funext i; fin_cases i; rfl
  have hx := BoundedFormula.IsExistential.realize_embedding h (inclusion D)
    (v := Empty.elim) (xs := ![n]) hp
  rw [he,hn] at hx
  exact hx

theorem upward_proves (p : Predicate) (h : Sigma p) (a : ∃ n, standard p n) :
    ProvesB (conSentence (interpret p)).not := by
  obtain ⟨n,hn⟩ := a
  apply (proves_iff_models _).mpr
  intro D
  rw [Sentence.realize_not,con_meaning]
  exact fun hc => hc _ ((interpret_iff D p _).mpr (upward D p h n hn))

section StandardModel
variable {n : ℕ}

private theorem std_close (φ : lang.Formula (Fin n)) :
    ℕ ⊨ close φ ↔ ∀ v : Fin n → ℕ, φ.Realize v := by
  unfold close Sentence.Realize
  rw [BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr φ

private theorem std_bind (φ : Family n) (v : Fin n → ℕ) (w : Fin 1 → ℕ) :
    (bindLast φ).Realize v w ↔ φ.Realize (Sum.elim v w) := by
  unfold bindLast
  rw [BoundedFormula.realize_relabel,Formula.Realize,Function.comp_id,
    Fin.castAdd_zero,Fin.cast_refl,Function.comp_id,
    Subsingleton.elim (w ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) default]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

private theorem std_zero (φ : Family n) (v : Fin n → ℕ) :
    (atZero φ).Realize v ↔ (bindLast φ).Realize v ![0] := by
  rw [std_bind]
  unfold atZero Formula.Realize
  rw [BoundedFormula.realize_subst]
  have hv :
      (fun a : Fin n ⊕ Fin 1 =>
        (Sum.elim (Term.var (L := lang)) (fun _ => z) a).realize v) =
      Sum.elim v ![0] := by
    funext a
    cases a with
    | inl i => rfl
    | inr i => fin_cases i; rfl
  rw [hv]

private theorem std_succ (φ : Family n) (v : Fin n → ℕ) (i : ℕ) :
    (bindLast (atSucc φ)).Realize v ![i] ↔ (bindLast φ).Realize v ![i+1] := by
  rw [std_bind,std_bind]
  unfold atSucc Formula.Realize
  rw [BoundedFormula.realize_subst]
  have hv :
      (fun a : Fin n ⊕ Fin 1 =>
        (Sum.elim (fun k => Term.var (.inl k)) (fun k => s (.var (.inr k))) a).realize
          (Sum.elim v ![i])) =
      Sum.elim v ![i+1] := by
    funext a
    cases a with
    | inl k => rfl
    | inr k => fin_cases k; rfl
  rw [hv]

theorem std_induction (φ : Family n) : ℕ ⊨ inductionSentence φ := by
  unfold inductionSentence
  rw [std_close]
  intro v
  rw [Formula.realize_imp,Formula.realize_imp,std_zero,
    BoundedFormula.realize_alls,BoundedFormula.realize_alls]
  intro h0 hs w
  have all (i : ℕ) : (bindLast φ).Realize v ![i] := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (std_succ φ v i).mp (BoundedFormula.realize_imp.mp (hs ![i]) ih)
  have hw : ![w 0] = w := by funext k; fin_cases k; rfl
  have h := all (w 0)
  rwa [hw] at h

theorem model_std : ℕ ⊨ theory := by
  constructor
  intro σ h
  change Axiom σ at h
  cases h with
  | nz =>
    unfold noZero
    rw [std_close]
    intro v
    rw [Formula.realize_not,Formula.realize_equal]
    exact Nat.succ_ne_zero (v 0)
  | inj =>
    unfold injective
    rw [std_close]
    intro v
    rw [Formula.realize_imp,Formula.realize_equal,Formula.realize_equal]
    exact fun e => Nat.succ.inj e
  | add0 =>
    unfold plusZero
    rw [std_close]
    intro v
    rw [Formula.realize_equal]
    exact Nat.add_zero (v 0)
  | addS =>
    unfold plusSucc
    rw [std_close]
    intro v
    rw [Formula.realize_equal]
    exact Nat.add_succ (v 0) (v 1)
  | mul0 =>
    unfold timesZero
    rw [std_close]
    intro v
    rw [Formula.realize_equal]
    exact Nat.mul_zero (v 0)
  | mulS =>
    unfold timesSucc
    rw [std_close]
    intro v
    rw [Formula.realize_equal]
    exact Nat.mul_succ (v 0) (v 1)
  | ind φ => exact std_induction φ

theorem standard_sound (σ : lang.Sentence) (h : Ground.Derivation (theory ∪ {σ.not}) []) :
    ℕ ⊨ σ := by
  by_contra bad
  haveI : ℕ ⊨ theory ∪ {σ.not} :=
    Theory.model_union_iff.mpr ⟨model_std, Theory.model_singleton_iff.mpr
      ((Sentence.realize_not _).mpr bad)⟩
  exact Ground.soundness (Theory.Model.isSatisfiable ℕ) h

end StandardModel
end BoffaF.Obstruction.PA
