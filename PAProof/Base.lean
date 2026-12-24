import BoffaF.PA

/-!
# Models of PA

Fix any model N of PA, possibly nonstandard. N is an ordered semiring.
`D P` says that P is expressed by a formula with parameters from N.
Induction is available for such properties only.
-/

namespace PAProof
open FirstOrder Language
open BoffaF.Obstruction.PA (Fn lang theory Axiom Family noZero injective plusZero plusSucc timesZero
  timesSucc inductionSentence close bindLast atZero atSucc)
open BoffaF.Obstruction

/-- The fixed model of PA. -/
class Gnd where
  N : Type
  str : lang.Structure N
  ne : Nonempty N
  h : N ⊨ theory
  /-- Set to true only for the standard numbers, where every property has induction. -/
  full : Prop
  fi : full → ∀ P : N → Prop, P (Structure.funMap (L := lang) Fn.zero Fin.elim0) →
    (∀ n, P n → P (Structure.funMap (L := lang) Fn.succ ![n])) → ∀ n, P n

variable [G : Gnd]
abbrev N := G.N
instance : lang.Structure N := G.str
instance : Nonempty N := G.ne

instance : Zero N := ⟨Structure.funMap (L := lang) Fn.zero Fin.elim0⟩
def S (x : N) : N := Structure.funMap (L := lang) Fn.succ ![x]
instance : Add N := ⟨fun x y => Structure.funMap (L := lang) Fn.plus ![x, y]⟩
instance : Mul N := ⟨fun x y => Structure.funMap (L := lang) Fn.times ![x, y]⟩
instance : One N := ⟨S 0⟩
theorem one_def : (1 : N) = S 0 := rfl

section terms
variable {α : Type} (v : α → N)
theorem r_z : (PA.z : lang.Term α).realize v = 0 := by
  simp only [PA.z, Term.realize]; exact congrArg _ (Subsingleton.elim _ _)
theorem r_s (a : lang.Term α) : (PA.s a).realize v = S (a.realize v) := by
  simp only [PA.s, Term.realize]; refine congrArg _ (funext fun i => ?_); fin_cases i; rfl
theorem r_plus (a b : lang.Term α) : (PA.plus a b).realize v = a.realize v + b.realize v := by
  simp only [PA.plus, Term.realize]; refine congrArg _ (funext fun i => ?_); fin_cases i <;> rfl
theorem r_times (a b : lang.Term α) : (PA.times a b).realize v = a.realize v * b.realize v := by
  simp only [PA.times, Term.realize]; refine congrArg _ (funext fun i => ?_); fin_cases i <;> rfl
end terms

theorem close_iff {n} (φ : lang.Formula (Fin n)) : N ⊨ close φ ↔ ∀ v : Fin n → N, φ.Realize v := by
  unfold close Sentence.Realize
  rw [BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr φ

theorem ax {σ : lang.Sentence} (h : Axiom σ) : N ⊨ σ := G.h.realize_of_mem σ h

theorem S_ne (x : N) : S x ≠ 0 := by
  have := (close_iff _).mp (ax .nz) ![x]
  rw [Formula.realize_not, Formula.realize_equal, r_s, r_z] at this; exact this
theorem S_inj {x y : N} (e : S x = S y) : x = y := by
  have := (close_iff _).mp (ax .inj) ![x, y]
  rw [Formula.realize_imp, Formula.realize_equal, Formula.realize_equal, r_s, r_s] at this; exact this e
theorem add_z (x : N) : x + 0 = x := by
  have := (close_iff _).mp (ax .add0) ![x]
  rw [Formula.realize_equal, r_plus, r_z] at this; exact this
theorem add_S (x y : N) : x + S y = S (x + y) := by
  have := (close_iff _).mp (ax .addS) ![x, y]
  rw [Formula.realize_equal, r_plus, r_s, r_s, r_plus] at this; exact this
theorem mul_z (x : N) : x * 0 = 0 := by
  have := (close_iff _).mp (ax .mul0) ![x]
  rw [Formula.realize_equal, r_times, r_z] at this; exact this
theorem mul_S (x y : N) : x * S y = x * y + x := by
  have := (close_iff _).mp (ax .mulS) ![x, y]
  rw [Formula.realize_equal, r_times, r_plus, r_times, r_s] at this; exact this

/-! ## Definability -/

/-- P is expressed by one formula with parameters. The variables are named by standard numbers. -/
def D (P : (ℕ → N) → Prop) : Prop :=
  G.full ∨ ∃ φ : lang.Formula (N ⊕ ℕ), ∀ v, φ.Realize (Sum.elim id v) ↔ P v
/-- t is given by a term with parameters. -/
def Tm (t : (ℕ → N) → N) : Prop := ∃ s : lang.Term (N ⊕ ℕ), ∀ v, s.realize (Sum.elim id v) = t v

theorem Tm.var (i : ℕ) : Tm fun v => v i := ⟨.var (.inr i), fun _ => rfl⟩
theorem Tm.const (c : N) : Tm fun _ => c := ⟨.var (.inl c), fun _ => rfl⟩
theorem Tm.succ {s} (h : Tm s) : Tm fun v => S (s v) := by
  obtain ⟨a, h⟩ := h; exact ⟨PA.s a, fun v => by rw [r_s, h]⟩
theorem Tm.add {s t} (h : Tm s) (k : Tm t) : Tm fun v => s v + t v := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k; exact ⟨PA.plus a b, fun v => by rw [r_plus, h, k]⟩
theorem Tm.mul {s t} (h : Tm s) (k : Tm t) : Tm fun v => s v * t v := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k; exact ⟨PA.times a b, fun v => by rw [r_times, h, k]⟩

theorem D.congr {P Q} (h : D P) (e : ∀ v, Q v ↔ P v) : D Q := by
  rcases h with h | ⟨φ, h⟩
  · exact .inl h
  exact .inr ⟨φ, fun v => (h v).trans (e v).symm⟩
theorem D.eq {s t} (h : Tm s) (k : Tm t) : D fun v => s v = t v := by
  obtain ⟨a, h⟩ := h; obtain ⟨b, k⟩ := k
  exact .inr ⟨a.equal b, fun v => by rw [Formula.realize_equal, h, k]⟩
theorem D.imp {P Q} (h : D P) (k : D Q) : D fun v => P v → Q v := by
  rcases h with h | ⟨a, h⟩
  · exact .inl h
  rcases k with k | ⟨b, k⟩
  · exact .inl k
  exact .inr ⟨a.imp b, fun v => by rw [Formula.realize_imp, h, k]⟩
theorem D.const (p : Prop) : D fun _ => p := by
  by_cases h : p
  · exact (D.eq (.const 0) (.const 0)).congr fun _ => by simp [h]
  · exact (D.eq (.const (S 0)) (.const 0)).congr fun _ => by simp [h, S_ne]
theorem D.not {P} (h : D P) : D fun v => ¬ P v := h.imp (.const False)
theorem D.and {P Q} (h : D P) (k : D Q) : D fun v => P v ∧ Q v :=
  (h.imp k.not).not.congr fun v => by tauto
theorem D.ex (i : ℕ) {P} (h : D P) : D fun v => ∃ x, P (Function.update v i x) := by
  rcases h with h | ⟨φ, h⟩
  · exact .inl h
  let g : N ⊕ ℕ → (N ⊕ ℕ) ⊕ Fin 1 := Sum.elim (fun c => .inl (.inl c))
    fun j => if j = i then .inr 0 else .inl (.inr j)
  let ψ : lang.BoundedFormula (N ⊕ ℕ) 1 := BoundedFormula.relabel (n := 1) (k := 0) g φ
  refine .inr ⟨ψ.ex, fun v => ?_⟩
  unfold Formula.Realize
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun x => ?_
  have : ψ.Realize (Sum.elim id v) (Fin.snoc default x) ↔
      φ.Realize (Sum.elim id (Function.update v i x)) := by
    refine (BoundedFormula.realize_relabel).trans ?_
    unfold Formula.Realize
    refine iff_of_eq (congrArg₂ _ (funext fun a => ?_) (Subsingleton.elim _ _))
    rcases a with c | j
    · rfl
    · by_cases e : j = i
      · subst e; simp [g, Fin.snoc]
      · simp [g, e]
  exact this.trans (h _)
theorem D.subst {P} (h : D P) {t : ℕ → (ℕ → N) → N} (ht : ∀ i, Tm (t i)) :
    D fun v => P fun i => t i v := by
  rcases h with h | ⟨φ, h⟩
  · exact .inl h
  choose s hs using ht
  refine .inr ⟨φ.subst (Sum.elim (fun c => .var (.inl c)) s), fun v => ?_⟩
  unfold Formula.Realize
  rw [BoundedFormula.realize_subst]
  refine Iff.trans (iff_of_eq (congrArg₂ _ (funext fun a => ?_) rfl)) (h _)
  rcases a with c | j
  · rfl
  · exact hs j v

/-- Induction for definable properties. -/
theorem induct {P : N → Prop} (h : D fun v => P (v 0)) (h0 : P 0) (hs : ∀ n, P n → P (S n)) (n : N) :
    P n := by
  classical
  rcases h with h | ⟨φ, h⟩
  · exact G.fi h P h0 hs n
  let F := φ.freeVarFinset
  let k := F.card
  let e : F ≃ Fin k := F.equivFin
  let par : Fin k → N := fun i => Sum.elim id (fun _ => 0) (e.symm i).1
  let g : F → Fin k ⊕ Fin 1 := fun a => if a.1 = .inr 0 then .inr 0 else .inl (e a)
  let ψ : Family k := φ.restrictFreeVar g
  have hψ : ∀ x, ψ.Realize (Sum.elim par fun _ => x) ↔ P x := by
    intro x
    refine Iff.trans ?_ (h (Function.update (fun _ => 0) 0 x))
    refine BoundedFormula.realize_restrictFreeVar (φ := φ) (f := g)
      (Sum.elim id (Function.update (fun _ => 0) 0 x)) fun a => ?_
    by_cases c : a.1 = .inr 0
    · simp [g, c]
    · simp only [g, c, if_false, Sum.elim_inl, par, Equiv.symm_apply_apply]
      rcases h : a.1 with m | j
      · rfl
      · have : j ≠ 0 := fun h' => c (by rw [h, h'])
        simp [this]
  have key := (close_iff _).mp (ax (.ind ψ)) par
  have b1 : ∀ w : Fin 1 → N, (bindLast ψ).Realize par w ↔ P (w 0) := by
    intro w
    unfold bindLast
    rw [BoundedFormula.realize_relabel, ← hψ, Formula.Realize]
    refine iff_of_eq (congrArg₂ _ (funext fun a => ?_) (Subsingleton.elim _ _))
    rcases a with a | a
    · rfl
    · fin_cases a; rfl
  have b0 : (atZero ψ).Realize par ↔ P 0 := by
    unfold atZero Formula.Realize
    rw [BoundedFormula.realize_subst, ← hψ, Formula.Realize]
    refine iff_of_eq (congrArg₂ _ (funext fun a => ?_) rfl)
    rcases a with a | a
    · rfl
    · exact r_z _
  have bS : ∀ w : Fin 1 → N, (bindLast (atSucc ψ)).Realize par w ↔ P (S (w 0)) := by
    intro w
    unfold bindLast atSucc
    rw [BoundedFormula.realize_relabel, BoundedFormula.realize_subst, ← hψ, Formula.Realize]
    refine iff_of_eq (congrArg₂ _ (funext fun a => ?_) (Subsingleton.elim _ _))
    rcases a with a | a
    · rfl
    · fin_cases a; simp only [Sum.elim_inr]; rw [r_s]; rfl
  rw [Formula.realize_imp, Formula.realize_imp, b0, BoundedFormula.realize_alls,
    BoundedFormula.realize_alls] at key
  refine (b1 ![n]).mp (key h0 (fun w => ?_) ![n])
  rw [BoundedFormula.realize_imp, b1, bS]
  exact hs _
end PAProof
