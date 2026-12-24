import BoffaF.Syntax
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# A countable model in which infinite sets split

Start with a structure (M, E, S) having an element for every finite set of
its points. The link symbol is used temporarily for the graph of a function
choosing a part of each set. For each n, one asks that a set with 2n members
is cut into two parts with at least n members each. Finitely many of these
requirements are met on M itself. Compactness then gives a countable model
of all of them which satisfies every sentence about (M, E, S).
-/

namespace ExactMac.Splitting
open FirstOrder Language BoffaF.FO Set

variable {b : Bool} {m n : ℕ} {M : Type}

/-- A block of existential quantifiers. -/
def exN : (n : ℕ) → P b (m + n) → P b m
  | 0, φ => φ
  | n + 1, φ => exN n φ.ex

theorem sat_exN [(L b).Structure M] : ∀ (n : ℕ) (φ : P b (m + n)) (w : Fin m → M),
    sat (exN n φ) w ↔ ∃ u : Fin n → M, sat φ (Fin.append w u)
  | 0, φ, w => by
    have h (u : Fin 0 → M) : Fin.append w u = w := by
      rw [Subsingleton.elim u Fin.elim0, Fin.append_elim0]; rfl
    simp only [h, exN, exists_const]
  | n + 1, φ, w => by
    rw [exN, sat_exN n]
    simp only [sat_ex]
    constructor
    · rintro ⟨u, x, h⟩
      refine ⟨Fin.snoc u x, ?_⟩
      rw [Fin.append_snoc]; exact h
    · rintro ⟨u, h⟩
      refine ⟨Fin.init u, u (Fin.last n), ?_⟩
      rw [← Fin.append_snoc, Fin.snoc_init_self]; exact h

/-- At least n points satisfy ψ. -/
noncomputable def count (n : ℕ) (ψ : T b (m + n) → P b (m + n)) : P b m :=
  exN n ((BoundedFormula.iInf fun i : Fin n => ψ (v (Fin.natAdd m i))) ⊓
    BoundedFormula.iInf fun p : {p : Fin n × Fin n // p.1 ≠ p.2} =>
      (eql (v (Fin.natAdd m p.1.1)) (v (Fin.natAdd m p.1.2))).not)

theorem le_encard {A : Set M} : (n : ℕ∞) ≤ A.encard ↔
    ∃ u : Fin n → M, Function.Injective u ∧ ∀ i, u i ∈ A := by
  constructor
  · intro h
    obtain ⟨t, ht, e⟩ := exists_subset_encard_eq h
    have f : t.Finite := finite_of_encard_eq_coe e
    have hc : Nat.card t = n := by
      have := f.cast_ncard_eq; rw [e] at this; exact_mod_cast this
    haveI := f.to_subtype
    let q := (Finite.equivFinOfCardEq hc).symm
    exact ⟨fun i => (q i).1, fun i j h => q.injective (Subtype.ext h), fun i => ht (q i).2⟩
  · rintro ⟨u, hu, h⟩
    calc (n : ℕ∞) = (range u).encard := by
          rw [← image_univ, hu.encard_image, encard_univ]; simp
      _ ≤ _ := encard_le_encard (range_subset_iff.mpr h)

theorem sat_count [(L b).Structure M] (ψ : T b (m + n) → P b (m + n)) (w : Fin m → M)
    (A : Set M) (h : ∀ (u : Fin n → M) i,
      sat (ψ (v (Fin.natAdd m i))) (Fin.append w u) ↔ u i ∈ A) :
    sat (count n ψ) w ↔ (n : ℕ∞) ≤ A.encard := by
  rw [count, sat_exN, le_encard]
  refine exists_congr fun u => ?_
  rw [sat_inf, and_comm]
  refine and_congr ?_ ?_
  · refine BoundedFormula.realize_iInf.trans ?_
    constructor
    · intro k i j e
      by_contra ne
      refine k ⟨(i, j), ne⟩ ?_
      change Fin.append w u _ = Fin.append w u _
      simpa using e
    · rintro k ⟨⟨i, j⟩, ne⟩ e
      change Fin.append w u _ = Fin.append w u _ at e
      exact ne (k (by simpa using e))
  · exact BoundedFormula.realize_iInf.trans (forall_congr' (h u))

theorem infinite_iff {A : Set M} : A.Infinite ↔ ∀ n : ℕ, (n : ℕ∞) ≤ A.encard := by
  rw [← encard_eq_top_iff]
  constructor
  · intro h n; rw [h]; exact le_top
  · intro h; exact ENat.eq_top_iff_forall_ge.mpr h

def ext (E : M → M → Prop) (a : M) : Set M := {x | E x a}

/-- The members of the first variable are counted, possibly cut by the second. -/
noncomputable def whole (n : ℕ) : P true 2 := count n fun x => mem x (v (Fin.castAdd n 0))
noncomputable def inside (n : ℕ) : P true 2 :=
  count n fun x => mem x (v (Fin.castAdd n 0)) ⊓ mem x (v (Fin.castAdd n 1))
noncomputable def outside (n : ℕ) : P true 2 :=
  count n fun x => mem x (v (Fin.castAdd n 0)) ⊓ (mem x (v (Fin.castAdd n 1))).not

noncomputable def splitAx (n : ℕ) : P true 0 :=
  .all (.all (.imp (link (v 0) (v 1)) (.imp (whole (2 * n)) (inside n ⊓ outside n))))

def totalAx : P true 0 := .all (.ex (link (v 0) (v 1)))

/-- The pure number of members of the constant. -/
noncomputable def manyAx (n : ℕ) : P true 0 := count n fun x => mem x s

theorem many_eval [(L true).Structure M] (n : ℕ) :
    M ⊨ manyAx n ↔ (n : ℕ∞) ≤ (ext (elem true M) (points M)).encard := by
  rw [sent_eval]
  apply sat_count
  intro u i
  rw [sat_mem, val_v, val_s, Fin.append_right]; rfl

theorem split_eval [(L true).Structure M] (n : ℕ) :
    M ⊨ splitAx n ↔ ∀ a c, imageRel M a c →
      ((2 * n : ℕ) : ℕ∞) ≤ (ext (elem true M) a).encard →
      (n : ℕ∞) ≤ (ext (elem true M) a ∩ ext (elem true M) c).encard ∧
      (n : ℕ∞) ≤ (ext (elem true M) a \ ext (elem true M) c).encard := by
  rw [sent_eval]
  simp only [splitAx, sat_all, sat_imp, sat_link, val_v, sat_inf]
  refine forall_congr' fun a => forall_congr' fun c => ?_
  refine imp_congr Iff.rfl (imp_congr ?_ (and_congr ?_ ?_))
  · apply sat_count
    intro u i
    rw [sat_mem, val_v, val_v, Fin.append_right, Fin.append_left]; rfl
  · apply sat_count
    intro u i
    rw [sat_inf, sat_mem, sat_mem, val_v, val_v, val_v, Fin.append_right, Fin.append_left,
      Fin.append_left]; rfl
  · apply sat_count
    intro u i
    rw [sat_inf, sat_not, sat_mem, sat_mem, val_v, val_v, val_v, Fin.append_right,
      Fin.append_left, Fin.append_left]; rfl

theorem total_eval [(L true).Structure M] :
    M ⊨ totalAx ↔ ∀ a, ∃ c, imageRel M a c := by
  rw [sent_eval]
  simp only [totalAx, sat_all, sat_ex, sat_link, val_v]
  exact Iff.rfl

def FiniteSets (E : M → M → Prop) : Prop := ∀ t : Set M, t.Finite → ∃ a, ext E a = t

/-- One finite part serves all requests up to N. -/
theorem halves {E : M → M → Prop} (h : FiniteSets E) (N : ℕ) (a : M) :
    ∃ c, ∀ n ≤ N, ((2 * n : ℕ) : ℕ∞) ≤ (ext E a).encard →
      (n : ℕ∞) ≤ (ext E a ∩ ext E c).encard ∧ (n : ℕ∞) ≤ (ext E a \ ext E c).encard := by
  obtain ⟨k, hk, hl, hm⟩ : ∃ k : ℕ, ((2 * k : ℕ) : ℕ∞) ≤ (ext E a).encard ∧
      k ≤ N ∧ ∀ n ≤ N, ((2 * n : ℕ) : ℕ∞) ≤ (ext E a).encard → n ≤ k := by
    classical
    refine ⟨Nat.findGreatest (fun k => ((2 * k : ℕ) : ℕ∞) ≤ (ext E a).encard) N,
      ?_, Nat.findGreatest_le _, fun n hn h => Nat.le_findGreatest hn h⟩
    exact Nat.findGreatest_spec (P := fun k => ((2 * k : ℕ) : ℕ∞) ≤ (ext E a).encard)
      (Nat.zero_le N) (by simp)
  obtain ⟨t, ht, e⟩ := exists_subset_encard_eq
    (show (k : ℕ∞) ≤ (ext E a).encard from
      le_trans (by exact_mod_cast (by omega : k ≤ 2 * k)) hk)
  obtain ⟨c, hc⟩ := h t (finite_of_encard_eq_coe e)
  refine ⟨c, fun n hn h2 => ?_⟩
  have nk : (n : ℕ∞) ≤ k := by exact_mod_cast hm n hn h2
  rw [hc, inter_eq_right.mpr ht, e]
  refine ⟨nk, nk.trans ?_⟩
  have := encard_diff_add_encard_of_subset ht
  rw [e] at this
  rw [← this, two_mul, Nat.cast_add] at hk
  exact (ENat.add_le_add_iff_right (ENat.coe_ne_top k)).mp hk

/-- The sentences not depending on the temporary symbol. -/
def Pure (E : M → M → Prop) (S : M) : (L true).Theory :=
  {σ | ∀ F, @Sentence.Realize (L true) M (boffaStructure E S F) σ}

theorem extension (E : M → M → Prop) (S : M) (h : FiniteSets E) :
    ∃ (D : Type) (_ : (L true).Structure D), Countable D ∧
      (∀ σ ∈ Pure E S, D ⊨ σ) ∧
      ∀ a : D, (ext (elem true D) a).Infinite → ∃ c,
        (ext (elem true D) a ∩ ext (elem true D) c).Infinite ∧
        (ext (elem true D) a \ ext (elem true D) c).Infinite := by
  let W : (L true).Theory := Pure E S ∪ ({totalAx} ∪ range splitAx)
  have con : Ground.Consistent W := by
    apply Ground.consistent_iff_finite.mpr
    intro t ht
    obtain ⟨N, hN⟩ : ∃ N, ∀ σ ∈ t, σ ∈ Pure E S ∨ σ = totalAx ∨ ∃ n ≤ N, σ = splitAx n := by
      classical
      induction t using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert τ t _ ih =>
        obtain ⟨N, hN⟩ := ih fun σ hσ => ht (Finset.mem_insert_of_mem hσ)
        rcases ht (Finset.mem_insert_self τ t) with k | k | ⟨n, rfl⟩
        · refine ⟨N, fun σ hσ => ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσ
          · exact Or.inl k
          · exact hN σ hσ
        · refine ⟨N, fun σ hσ => ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσ
          · exact Or.inr (Or.inl k)
          · exact hN σ hσ
        · refine ⟨max N n, fun σ hσ => ?_⟩
          rcases Finset.mem_insert.mp hσ with rfl | hσ
          · exact Or.inr (Or.inr ⟨n, le_max_right _ _, rfl⟩)
          · rcases hN σ hσ with k | k | ⟨i, hi, k⟩
            · exact Or.inl k
            · exact Or.inr (Or.inl k)
            · exact Or.inr (Or.inr ⟨i, hi.trans (le_max_left _ _), k⟩)
    choose g hg using halves h N
    letI : Nonempty M := ⟨S⟩
    letI : (L true).Structure M := boffaStructure E S fun a c => c = g a
    haveI : M ⊨ (t : (L true).Theory) := by
      refine (Theory.model_iff _).mpr fun σ hσ => ?_
      rcases hN σ hσ with k | rfl | ⟨n, hn, rfl⟩
      · exact k _
      · exact total_eval.mpr fun a => ⟨g a, rfl⟩
      · refine (split_eval n).mpr fun a c hc => ?_
        have hc : c = g a := hc
        rw [hc]; exact hg a n hn
    exact Ground.soundness (Theory.Model.isSatisfiable M)
  letI : Countable (L true).Symbols := boffa_countable
  obtain ⟨D, cD⟩ := Ground.countable_model con
  have mem : ∀ {σ}, σ ∈ W → D ⊨ σ := fun hσ => Theory.realize_sentence_of_mem W hσ
  refine ⟨D, inferInstance, cD, fun σ hσ => mem (Or.inl hσ), fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := total_eval.mp (mem (Or.inr (Or.inl rfl))) a
  have k := fun n => (split_eval n).mp (mem (Or.inr (Or.inr ⟨n, rfl⟩))) a c hc
    (infinite_iff.mp ha _)
  exact ⟨c, infinite_iff.mpr fun n => (k n).1, infinite_iff.mpr fun n => (k n).2⟩

end ExactMac.Splitting
