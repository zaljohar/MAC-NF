import ExactMac.ShortList

/-!
# The six axioms give the short list, and so all of NF
-/

namespace ShortList
/-! ## The six axioms give the list -/

section
open ExactMac.Typed
variable [G : Gnd]

/-- One stratified existence statement with parameters w. The new set
collects the values of the variable 0. -/
theorem collect {n : ℕ} {τ : Fin (n+1) → ℕ} {P : (Fin (n+1) → U) → Prop}
    (h : Sd (fun _ => G.M.N.interRel) τ P) (w : Fin n → U) :
    ∃ X, ∀ z, E z X ↔ P (Fin.cons (α := fun _ => U) z w) := by
  obtain ⟨R, d, h⟩ := h
  let p : ℕ → U := fun k => if e : k.unpair.2 % 2 = 0 ∧ 0 < k.unpair.2 ∧ k.unpair.2 / 2 - 1 < n
    then w ⟨k.unpair.2 / 2 - 1, e.2.2⟩ else G.M.N.interRel
  obtain ⟨a, ha⟩ := d.collect p (Nat.pair (τ 0) 0)
  refine ⟨a, fun z => (ha z).trans ((h _ fun l k => ?_).trans (iff_of_eq (congrArg P ?_)))⟩
  · have : Nat.pair l (2*k+1) ≠ Nat.pair (τ 0) 0 := fun e => by
      have := (Nat.pair_eq_pair.mp e).2; omega
    have o : ¬ (2*k+1) % 2 = 0 := by omega
    simp [DirectCompiler.Update, this, p, o]
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [DirectCompiler.Update]
    · have : Nat.pair (τ j.succ) (2*(j.val+1)) ≠ Nat.pair (τ 0) 0 := fun e => by
        have := (Nat.pair_eq_pair.mp e).2; omega
      have e : 2*(j.val+1)/2 - 1 = j.val := by omega
      simp [DirectCompiler.Update, this, p]

variable {c : ℕ → U} {n : ℕ} {τ : Fin n → ℕ}
theorem sdEx (t : ℕ) {P : (Fin n → U) → U → Prop}
    (h : Sd c (Fin.snoc (α := fun _ => ℕ) τ t) fun v => P (fun i => v i.castSucc) (v (Fin.last n))) :
    Sd c τ fun v => ∃ x, P v x :=
  (Sd.ex t (P := fun v => P (fun i => v i.castSucc) (v (Fin.last n))) h).congr fun v => by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
theorem sdAll (t : ℕ) {P : (Fin n → U) → U → Prop}
    (h : Sd c (Fin.snoc (α := fun _ => ℕ) τ t) fun v => P (fun i => v i.castSucc) (v (Fin.last n))) :
    Sd c τ fun v => ∀ x, P v x :=
  (Sd.all t (P := fun v => P (fun i => v i.castSucc) (v (Fin.last n))) h).congr fun v => by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
theorem sdImp {P Q : (Fin n → U) → Prop} (h : Sd c τ P) (k : Sd c τ Q) : Sd c τ fun v => P v → Q v :=
  (h.not.or k).congr fun _ => imp_iff_not_or.symm

theorem sdSg (u x : Fin n) (h : τ u = τ x + 1) : Sd c τ fun v => Sg E (v u) (v x) :=
  sdAll (τ x) (.iff (.mem _ _ (by simp [h])) (.eq _ _ (by simp)))
theorem sdTwo (u x y : Fin n) (h : τ u = τ x + 1) (h' : τ y = τ x) :
    Sd c τ fun v => ∀ w, E w (v u) ↔ w = v x ∨ w = v y :=
  sdAll (τ x) (.iff (.mem _ _ (by simp [h])) (.or (.eq _ _ (by simp)) (.eq _ _ (by simp [h']))))
theorem sdPr (p x y : Fin n) (h : τ p = τ x + 2) (h' : τ y = τ x) :
    Sd c τ fun v => Pr E (v p) (v x) (v y) :=
  sdAll (τ x + 1) (.iff (.mem _ _ (by simp [h])) (.or (sdSg (Fin.last n) x.castSucc (by simp))
    (sdTwo (Fin.last n) x.castSucc y.castSucc (by simp) (by simp [h']))))
theorem sdVal (a d y : Fin n) (h : τ a = τ d + 3) (h' : τ y = τ d) :
    Sd c τ fun v => Val E (v a) (v d) (v y) :=
  sdAll (τ d) (.iff (sdEx (τ d + 2) (.and (sdPr (Fin.last _) d.castSucc.castSucc (Fin.last n).castSucc
    (by simp) (by simp)) (.mem _ _ (by simp [h])))) (.eq _ _ (by simp [h'])))
theorem sdUpd (b a d y : Fin n) (h : τ a = τ d + 3) (h1 : τ b = τ d + 3) (h' : τ y = τ d) :
    Sd c τ fun v => Upd E (v b) (v a) (v d) (v y) :=
  sdAll (τ d + 2) (.iff (.mem _ _ (by simp [h1])) (.or (.and (.mem _ _ (by simp [h]))
    (Sd.not (sdEx (τ d) (sdPr (Fin.last n).castSucc d.castSucc.castSucc (Fin.last _)
      (by simp) (by simp))))) (sdPr (Fin.last n) d.castSucc y.castSucc (by simp) (by simp [h']))))

/-- Every item of the short list holds in every model of the six axioms. -/
theorem finList : FinList (G.M.N.mem) where
  ext := G.M.ext
  empty := (collect (τ := ![0]) (P := fun v => ¬ v 0 = v 0) (Sd.eq 0 0 rfl).not ![]).imp
    fun X k z l => (k z).mp l rfl
  two x y := collect (τ := ![0, 0, 0]) (P := fun v => v 0 = v 1 ∨ v 0 = v 2)
    (.or (.eq 0 1 rfl) (.eq 0 2 rfl)) ![x, y]
  pair x y := collect (τ := ![1, 0, 0]) (P := fun v => Sg E (v 0) (v 1) ∨ ∀ w, E w (v 0) ↔ w = v 1 ∨ w = v 2)
    (.or (sdSg 0 1 rfl) (sdTwo 0 1 2 rfl rfl)) ![x, y]
  upd a d y := collect (τ := ![2, 3, 0, 0])
    (P := fun v => (E (v 0) (v 1) ∧ ¬ ∃ z, Pr E (v 0) (v 2) z) ∨ Pr E (v 0) (v 2) (v 3))
    (.or (.and (.mem 0 1 rfl) (Sd.not (sdEx 0 (sdPr (Fin.castSucc 0) (Fin.castSucc 2) (Fin.last 4) rfl rfl))))
      (sdPr 0 2 3 rfl rfl)) ![a, d, y]
  imp s t := collect (τ := ![0, 1, 1]) (P := fun v => E (v 0) (v 1) → E (v 0) (v 2))
    (sdImp (.mem 0 1 rfl) (.mem 0 2 rfl)) ![s, t]
  equal d e := collect (τ := ![3, 0, 0]) (P := fun v => ∃ y, Val E (v 0) (v 1) y ∧ Val E (v 0) (v 2) y)
    (sdEx 0 (.and (sdVal (Fin.castSucc 0) (Fin.castSucc 1) (Fin.last 3) rfl rfl)
      (sdVal (Fin.castSucc 0) (Fin.castSucc 2) (Fin.last 3) rfl rfl))) ![d, e]
  start := collect (τ := ![3]) (P := fun v => ∃ x y u, Sg E u x ∧ E x y ∧ Pr E (v 0) u y)
    (sdEx 0 (sdEx 1 (sdEx 1 (.and (sdSg 3 1 rfl) (.and (.mem 1 2 rfl) (sdPr 0 3 2 rfl rfl)))))) ![]
  raise e := collect (τ := ![3, 3]) (P := fun v => ∃ u w q u' w', Pr E q u w ∧ E q (v 1) ∧ Sg E u' u ∧
      Sg E w' w ∧ Pr E (v 0) u' w')
    (sdEx 0 (sdEx 0 (sdEx 2 (sdEx 1 (sdEx 1 (.and (sdPr 4 2 3 rfl rfl) (.and (.mem 4 1 rfl)
      (.and (sdSg 5 2 rfl) (.and (sdSg 6 3 rfl) (sdPr 0 5 6 rfl rfl)))))))))) ![e]
  member e d f := collect (τ := ![3, 3, 0, 0]) (P := fun v => ∃ u w p, Val E (v 0) (v 2) u ∧
      Val E (v 0) (v 3) w ∧ Pr E p u w ∧ E p (v 1))
    (sdEx 0 (sdEx 0 (sdEx 2 (.and (sdVal 0 2 4 rfl rfl) (.and (sdVal 0 3 5 rfl rfl)
      (.and (sdPr 6 4 5 rfl rfl) (.mem 6 1 rfl))))))) ![e, d, f]
  image k := collect (τ := ![1, 1]) (P := fun v => ∃ u, E u (v 1) ∧ Sg E (v 0) u)
    (sdEx 0 (.and (.mem 2 1 rfl) (sdSg 0 2 rfl))) ![k]
  every k s d := collect (τ := ![3, 1, 4, 0])
    (P := fun v => ∀ y, E y (v 1) → ∀ b, Upd E b (v 0) (v 3) y → E b (v 2))
    (sdAll 0 (sdImp (.mem 4 1 rfl) (sdAll 3 (sdImp (sdUpd 5 0 3 4 rfl rfl rfl) (.mem 5 2 rfl))))) ![k, s, d]
  slice a d s := collect (τ := ![0, 3, 0, 4]) (P := fun v => ∃ b, Upd E b (v 1) (v 2) (v 0) ∧ E b (v 3))
    (sdEx 3 (.and (sdUpd 4 1 2 0 rfl rfl rfl) (.mem 4 3 rfl))) ![a, d, s]
  lower s := collect (τ := ![0, 2]) (P := fun v => ∃ u, Sg E u (v 0) ∧ E u (v 1))
    (sdEx 1 (.and (sdSg 2 0 rfl) (.mem 2 1 rfl))) ![s]
end

/-- The six axioms give the list, and the list gives NF. -/
theorem nf_of_six (M : BoffaF.NF) : StrictHomogeneity.CoherentTagged.NFModel M.N.mem :=
  (@finList ⟨M⟩).full
end ShortList
