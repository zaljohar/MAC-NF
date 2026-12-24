import PAProof.Adequate
import BoffaF.Sigma

/-!
# PA proves: Mac is consistent if and only if NF is consistent

* `conMac` and `conNF` are explicit sentences of the language of PA.
* `conMac_true` and `conNF_true`: at the ordinary numbers they say exactly that
  the actual theories Mac and NF are consistent.
* `pa_proves`: there is a finite formal proof of `conMac ↔ conNF` from the
  axioms of PA (Q and induction for all formulas).
-/

namespace PAProof
open FirstOrder Language
open BoffaF.Obstruction BoffaF.Obstruction.PA

/-- The ordinary numbers. -/
noncomputable def Std : Gnd where
  N := ℕ
  str := inferInstance
  ne := inferInstance
  h := model_std
  full := True
  fi := fun _ P h0 hs n => by
    induction n with
    | zero => exact h0
    | succ n ih => exact hs n ih

theorem conMac_true : (ℕ ⊨ conMac) ↔ Ground.Consistent ExactMac.Mac :=
  letI := Std; conMac_iff'.trans (mac_means trivial)
theorem conNF_true : (ℕ ⊨ conNF) ↔ Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory :=
  letI := Std; conNF_iff'.trans (nf_means trivial)

/-- σ has a finite formal proof from the axioms of PA: PA together with the
negation of σ is refuted. -/
def Provable (σ : lang.Sentence) : Prop := Ground.Derivation (theory ∪ {σ.not}) []

instance : Countable lang.Symbols := by
  haveI : Countable (Σ n, lang.Functions n) := by
    have h : Function.Surjective fun i : Fin 4 => (![⟨0, Fn.zero⟩, ⟨1, Fn.succ⟩, ⟨2, Fn.plus⟩, ⟨2, Fn.times⟩] i : Σ n, lang.Functions n) := by
      rintro ⟨_, f⟩
      cases f
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
    exact h.countable
  haveI : IsEmpty (Σ n, lang.Relations n) := ⟨fun ⟨_, r⟩ => nomatch r⟩
  unfold Language.Symbols; infer_instance

/-- What holds in every model of PA has a proof from PA. -/
theorem provable_of_true {σ : lang.Sentence} (h : ∀ [Gnd], N ⊨ σ) : Provable σ := by
  by_contra c
  obtain ⟨M⟩ := Ground.completeness c
  have hM : M ⊨ theory ∪ {σ.not} := inferInstance
  obtain ⟨h1, h2⟩ := Theory.model_union_iff.mp hM
  letI : Gnd := ⟨M, inferInstance, inferInstance, h1, False, fun h => h.elim⟩
  exact (Sentence.realize_not _).mp (Theory.model_singleton_iff.mp h2) h

/-- PA proves Con(Mac) ↔ Con(NF). -/
theorem pa_proves : Provable (conMac.iff conNF) := provable_of_true fun {_} => by
  rw [Sentence.realize_iff, conMac_iff', conNF_iff']; exact mac_iff_nf
/-- The two directions. -/
theorem pa_proves_mac_nf : Provable (conMac.imp conNF) := provable_of_true fun {_} => by
  rw [Sentence.realize_imp, conMac_iff', conNF_iff']; exact mac_iff_nf.mp
theorem pa_proves_nf_mac : Provable (conNF.imp conMac) := provable_of_true fun {_} => by
  rw [Sentence.realize_imp, conMac_iff', conNF_iff']; exact mac_iff_nf.mpr
end PAProof
