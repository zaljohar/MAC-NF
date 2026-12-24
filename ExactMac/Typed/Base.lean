import BoffaF.CompilerBase

/-!
# Typed sets in a model of NF

Fix any model of NF. An internal type is a type whose elements are the members of
one set of the model, together with a level. A predicate is internal when
its extension is a set of the model. Pairs of objects of different levels
use iterated singletons, so every formula used below is stratified. The
type system of Lean keeps track of the levels.
-/

namespace ExactMac.Typed
open BoffaF FiveAxiomBasis DirectCompiler

/-- The fixed model of NF. -/
class Gnd where
  M : NF

variable [G : Gnd]
abbrev U := G.M.A
abbrev E : U → U → Prop := G.M.N.mem

theorem uext {x y : U} (h : ∀ z, E z x ↔ E z y) : x = y := G.M.ext x y h

/-! ## Stratified definitions with constants -/

def Sd (c : ℕ → U) {n : ℕ} (τ : Fin n → ℕ) (P : (Fin n → U) → Prop) : Prop :=
  ∃ Q, G.M.Definable Q ∧ ∀ ρ : ℕ → U, (∀ l k, ρ (Nat.pair l (2*k+1)) = c k) →
    (Q ρ ↔ P fun i => ρ (Nat.pair (τ i) (2*i.val)))

section
variable {c : ℕ → U} {n : ℕ} {τ : Fin n → ℕ} {P Q : (Fin n → U) → Prop}

theorem Sd.congr (h : Sd c τ P) (e : ∀ v, P v ↔ Q v) : Sd c τ Q := by
  obtain ⟨R, d, k⟩ := h; exact ⟨R, d, fun ρ hρ => (k ρ hρ).trans (e _)⟩
theorem Sd.and (h : Sd c τ P) (k : Sd c τ Q) : Sd c τ fun v => P v ∧ Q v := by
  obtain ⟨R, d, h⟩ := h; obtain ⟨R', d', k⟩ := k
  exact ⟨_, d.conj d', fun ρ hρ => and_congr (h ρ hρ) (k ρ hρ)⟩
theorem Sd.not (h : Sd c τ P) : Sd c τ fun v => ¬ P v := by
  obtain ⟨R, d, h⟩ := h
  exact ⟨_, d.neg, fun ρ hρ => not_congr (h ρ hρ)⟩
theorem Sd.or (h : Sd c τ P) (k : Sd c τ Q) : Sd c τ fun v => P v ∨ Q v :=
  (h.not.and k.not).not.congr fun v => by tauto
theorem Sd.iff (h : Sd c τ P) (k : Sd c τ Q) : Sd c τ fun v => (P v ↔ Q v) :=
  ((h.and k).or (h.not.and k.not)).congr fun v => by tauto

theorem Sd.mem (i j : Fin n) (h : τ j = τ i + 1) : Sd c τ fun v => E (v i) (v j) :=
  ⟨_, .mem (i := Nat.pair (τ i) (2*i.val)) (j := Nat.pair (τ j) (2*j.val))
    (by simp only [NF.level_pair]; exact h), fun _ _ => Iff.rfl⟩
theorem Sd.memc (i : Fin n) (k : ℕ) : Sd c τ fun v => E (v i) (c k) :=
  ⟨_, .mem (i := Nat.pair (τ i) (2*i.val)) (j := Nat.pair (τ i + 1) (2*k+1))
    (by simp only [NF.level_pair]), fun ρ hρ => by rw [hρ]⟩
theorem Sd.eq (i j : Fin n) (h : τ i = τ j) : Sd c τ fun v => v i = v j :=
  ⟨_, .eq (i := Nat.pair (τ i) (2*i.val)) (j := Nat.pair (τ j) (2*j.val))
    (by simp only [NF.level_pair]; exact h), fun _ _ => Iff.rfl⟩
theorem Sd.eqc (i : Fin n) (k : ℕ) : Sd c τ fun v => v i = c k :=
  ⟨_, .eq (i := Nat.pair (τ i) (2*i.val)) (j := Nat.pair (τ i) (2*k+1))
    (by simp only [NF.level_pair]), fun ρ hρ => by rw [hρ]⟩

theorem Sd.ex (t : ℕ) {P : (Fin (n+1) → U) → Prop}
    (h : Sd c (Fin.snoc (α := fun _ => ℕ) τ t) P) :
    Sd c τ fun v => ∃ x, P (Fin.snoc (α := fun _ => U) v x) := by
  obtain ⟨R, d, h⟩ := h
  refine ⟨_, d.ex (Nat.pair t (2*n)), fun ρ hρ => exists_congr fun x => ?_⟩
  have ne : ∀ a b, b ≠ 2*n → Update ρ (Nat.pair t (2*n)) x (Nat.pair a b) = ρ (Nat.pair a b) := by
    intro a b hb
    have : Nat.pair a b ≠ Nat.pair t (2*n) := fun e => hb (Nat.pair_eq_pair.mp e).2
    simp [Update, this, this.symm]
  refine (h _ fun l k => (ne _ _ (by omega)).trans (hρ l k)).trans (iff_of_eq (congrArg P ?_))
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Update]
  · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
    exact ne _ _ (by omega)
theorem Sd.all (t : ℕ) {P : (Fin (n+1) → U) → Prop}
    (h : Sd c (Fin.snoc (α := fun _ => ℕ) τ t) P) :
    Sd c τ fun v => ∀ x, P (Fin.snoc (α := fun _ => U) v x) :=
  (h.not.ex t).not.congr fun v => by simp
/-- A quantifier over the members of a constant. -/
theorem Sd.bex (k t : ℕ) {P : (Fin (n+1) → U) → Prop}
    (h : Sd c (Fin.snoc (α := fun _ => ℕ) τ t) P) :
    Sd c τ fun v => ∃ x, E x (c k) ∧ P (Fin.snoc (α := fun _ => U) v x) :=
  (((Sd.memc (Fin.last n) k).and h).ex t).congr fun v => by simp
end

theorem cut (c : ℕ → U) (l : ℕ) {P : U → Prop} (h : Sd c (fun _ : Fin 1 => l) fun v => P (v 0)) :
    ∃ A, ∀ z, E z A ↔ P z := by
  obtain ⟨R, d, h⟩ := h
  let p : ℕ → U := fun k => c ((k.unpair.2 - 1) / 2)
  obtain ⟨a, ha⟩ := d.collect p (Nat.pair l 0)
  refine ⟨a, fun z => (ha z).trans ?_⟩
  refine (h _ fun l' k => ?_).trans (iff_of_eq (congrArg P ?_))
  · have : Nat.pair l' (2*k+1) ≠ Nat.pair l 0 := fun e => by
      have := (Nat.pair_eq_pair.mp e).2; omega
    simp [Update, this, p]
  · simp [Update]

/-! ## Singletons and pairs -/

noncomputable def up2 (a b : U) : U := G.M.N.stroke (Compl G.M.N (G.M.N.singleton a)) (Compl G.M.N (G.M.N.singleton b))
theorem up2_mem (a b z : U) : E z (up2 a b) ↔ z = a ∨ z = b := by
  have h := G.M.N.mem_stroke (Compl G.M.N (G.M.N.singleton a)) (Compl G.M.N (G.M.N.singleton b)) z
  rw [mem_compl, mem_compl, G.M.N.mem_singleton, G.M.N.mem_singleton] at h
  exact h.trans (by tauto)

theorem up2_inj {a b c d : U} (h : up2 a b = up2 c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have k := fun z => (up2_mem a b z).symm.trans ((iff_of_eq (congrArg (E z) h)).trans (up2_mem c d z))
  have k1 := (k a).mp (.inl rfl); have k2 := (k b).mp (.inr rfl)
  have k3 := (k c).mpr (.inl rfl); have k4 := (k d).mpr (.inr rfl)
  rcases k1 with rfl | rfl <;> rcases k2 with rfl | rfl <;> simp_all

noncomputable def lift : ℕ → U → U
  | 0, x => x
  | p+1, x => up2 (lift p x) (lift p x)
theorem lift_inj : ∀ {p x y}, lift p x = lift p y → x = y
  | 0, _, _, h => h
  | _+1, _, _, h => lift_inj (by rcases up2_inj h with h | h <;> exact h.1)

noncomputable def ord (p q : ℕ) (x y : U) : U :=
  up2 (up2 (lift p x) (lift p x)) (up2 (lift p x) (lift q y))
theorem ord_inj {p q : ℕ} {a b c d : U} (e : ord p q a b = ord p q c d) : a = c ∧ b = d := by
  suffices lift p a = lift p c ∧ lift q b = lift q d from ⟨lift_inj this.1, lift_inj this.2⟩
  unfold ord at e
  rcases up2_inj e with ⟨h, k⟩ | ⟨h, k⟩
  · have h : lift p a = lift p c := by rcases up2_inj h with h | h <;> exact h.1
    rcases up2_inj k with k | k
    · exact k
    · exact ⟨h, k.2.trans (h.symm.trans k.1)⟩
  · rcases up2_inj h with h | h <;> rcases up2_inj k with k | k <;>
      exact ⟨k.1, k.2.trans (k.1.symm.trans (by first | exact h.1 | exact h.2))⟩

section
variable {c : ℕ → U} {n : ℕ} {τ : Fin n → ℕ}
theorem Sd.up2 (i j k : Fin n) (h : τ i = τ j) (h' : τ k = τ i + 1) :
    Sd c τ fun v => Typed.up2 (v i) (v j) = v k := by
  refine (Sd.all (τ i) (P := fun v => E (v (Fin.last n)) (v k.castSucc) ↔
    v (Fin.last n) = v i.castSucc ∨ v (Fin.last n) = v j.castSucc)
    (.iff (.mem _ _ (by simp [h'])) (.or (.eq _ _ (by simp)) (.eq _ _ (by simp [h]))))).congr fun v => ?_
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun e => uext fun z => (up2_mem _ _ z).trans (e z).symm, fun e z => e ▸ up2_mem _ _ z⟩
theorem Sd.lift (p : ℕ) : ∀ {n : ℕ} {τ : Fin n → ℕ} (i k : Fin n), τ k = τ i + p →
    Sd c τ fun v => Typed.lift p (v i) = v k := by
  induction p with
  | zero => exact fun i k h => .eq i k h.symm
  | succ p ih =>
    intro n τ i k h
    refine (Sd.ex (τ i + p) (P := fun v => Typed.lift p (v i.castSucc) = v (Fin.last n) ∧
      Typed.up2 (v (Fin.last n)) (v (Fin.last n)) = v k.castSucc)
      ((ih _ _ (by simp)).and (.up2 _ _ _ rfl (by simp; omega)))).congr fun v => ?_
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    exact ⟨by rintro ⟨x, rfl, e⟩; exact e, fun e => ⟨_, rfl, e⟩⟩
theorem Sd.ord {p q : ℕ} (i j k : Fin n) (h : τ i + p = τ j + q) (h' : τ k = τ i + p + 2) :
    Sd c τ fun v => Typed.ord p q (v i) (v j) = v k := by
  refine (Sd.ex (τ i + p) (P := fun v => Typed.lift p (v i.castSucc) = v (Fin.last n) ∧
    ∃ y, Typed.lift q (v j.castSucc) = y ∧ ∃ z, Typed.up2 (v (Fin.last n)) (v (Fin.last n)) = z ∧
    ∃ w, Typed.up2 (v (Fin.last n)) y = w ∧ Typed.up2 z w = v k.castSucc) (.and (.lift _ _ _ (by simp))
    ((Sd.ex (τ i + p) (P := fun v => Typed.lift q (v j.castSucc.castSucc) = v (Fin.last _) ∧
      ∃ z, Typed.up2 (v (Fin.last n).castSucc) (v (Fin.last n).castSucc) = z ∧
      ∃ w, Typed.up2 (v (Fin.last n).castSucc) (v (Fin.last _)) = w ∧
        Typed.up2 z w = v k.castSucc.castSucc) (.and (.lift _ _ _ (by simp; omega))
      ((Sd.ex (τ i + p + 1) (P := fun v =>
        Typed.up2 (v (Fin.last n).castSucc.castSucc) (v (Fin.last n).castSucc.castSucc) = v (Fin.last _) ∧
        ∃ w, Typed.up2 (v (Fin.last n).castSucc.castSucc) (v (Fin.last (n+1)).castSucc) = w ∧
          Typed.up2 (v (Fin.last _)) w = v k.castSucc.castSucc.castSucc) (.and (.up2 _ _ _ rfl (by simp))
        ((Sd.ex (τ i + p + 1) (P := fun v =>
          Typed.up2 (v (Fin.last n).castSucc.castSucc.castSucc)
            (v (Fin.last (n+1)).castSucc.castSucc) = v (Fin.last _) ∧
          Typed.up2 (v (Fin.last (n+2)).castSucc) (v (Fin.last _)) = v k.castSucc.castSucc.castSucc.castSucc)
          (.and (.up2 _ _ _ (by simp) (by simp)) (.up2 _ _ _ (by simp) (by simp; omega)))).congr
          fun v => by simp only [Fin.snoc_last, Fin.snoc_castSucc]))).congr
        fun v => by simp only [Fin.snoc_last, Fin.snoc_castSucc]))).congr
      fun v => by simp only [Fin.snoc_last, Fin.snoc_castSucc]))).congr fun v => ?_
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨x, rfl, y, rfl, z, rfl, w, rfl, e⟩; exact e
  · exact fun e => ⟨_, rfl, _, rfl, _, rfl, _, rfl, e⟩
end

end ExactMac.Typed
