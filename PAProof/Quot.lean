import PAProof.Seq

/-! # Definable choice, subtypes and quotients -/

namespace PAProof
variable [G : Gnd]
section
variable {X A : Type} [Cd X] [Cd A]
/-- Definable choice: take the element with the least code. -/
theorem skolem {R : X → A → Prop} (h : Dp fun p : X × A => R p.1 p.2) (e : ∀ x, ∃ a, R x a) :
    ∃ f : X → A, Df f ∧ ∀ x, R x (f x) := by
  have de := Df.el (A := A)
  let P : X → N → Prop := fun x n => ∃ a : A, Cd.el a = n ∧ R x a
  have dP : Dp fun p : X × N => P p.1 p.2 := by dsimp only [P]; pdf
  have dm := Df.mu (P := P) dP fun x => by obtain ⟨a, h⟩ := e x; exact ⟨_, a, rfl, h⟩
  have sp : ∀ x, P x (mu (P x)) := fun x => by
    obtain ⟨a, k⟩ := e x
    exact (mu_spec (P := P x) (by have := dP.slice x; exact this) ⟨a, rfl, k⟩).1
  choose f hf using sp
  exact ⟨f, Df.of_graph (R := fun x a => Cd.el a = mu (P x)) (by pdf) (fun x a =>
    ⟨fun e => e ▸ (hf x).1, fun e => Cd.inj ((hf x).1.trans e.symm)⟩), fun x => (hf x).2⟩

variable {P : A → Prop} (h : Dp P)
theorem Df.val1 : @Df _ {a // P a} A (Cd.sub h) _ Subtype.val := by
  letI := Cd.sub h
  exact Dp.two (fun _ x y => x = y) (.eq (.var 1) (.var 2)) fun a b => ⟨congrArg _, fun k => Cd.inj k⟩
theorem Df.into {f : X → {a // P a}} (hf : Df fun x => (f x).1) : @Df _ X {a // P a} _ (Cd.sub h) f := by
  letI := Cd.sub h
  have := Df.val1 h
  exact Df.of_graph (R := fun x a => (f x).1 = a.1) (by pdf) fun x a => Subtype.ext_iff
end

section
variable {A X : Type} [Cd A] [Cd X] (s : Setoid A) (h : Dp fun p : A × A => p.1 ≈ p.2)
/-- m is the least code of an element equivalent to a. -/
def LeC (s : Setoid A) (a : A) (m : N) : Prop :=
  (∃ b : A, b ≈ a ∧ Cd.el b = m) ∧ ∀ b : A, b ≈ a → m ≤ Cd.el b
include h in
theorem dLeC : Dp fun p : A × N => LeC s p.1 p.2 := by
  have de := Df.el (A := A)
  have h' : ∀ {Y : Type} [Cd Y] {f g : Y → A}, Df f → Df g → Dp fun y => f y ≈ g y := fun hf hg => h.comp2 (R := fun a b => a ≈ b) hf hg
  unfold LeC
  exact .and (Dp.ex (P := fun (p : A × N) b => b ≈ p.1 ∧ Cd.el b = p.2) (.and (h' (by pdf) (by pdf)) (by pdf)))
    (Dp.all (P := fun (p : A × N) b => b ≈ p.1 → p.2 ≤ Cd.el b) (.imp (h' (by pdf) (by pdf)) (by pdf)))
include h in
theorem leC_ex (a : A) : ∃ m, LeC s a m := by
  have de := Df.el (A := A)
  have h1 : Dp fun b : A => b ≈ a := h.comp2 (R := fun a b => a ≈ b) .id' (.const a)
  obtain ⟨m, ⟨b, e, rfl⟩, l⟩ := least (P := fun m => ∃ b : A, b ≈ a ∧ Cd.el b = m)
    (Dp.ex (P := fun (m : N) b => b ≈ a ∧ Cd.el b = m) (.and (h1.comp Df.snd0) (by pdf))) ⟨a, s.refl a, rfl⟩
  exact ⟨_, ⟨b, e, rfl⟩, fun c hc => not_lt.mp fun k => l _ k ⟨c, hc, rfl⟩⟩
theorem LeC.uniq {s : Setoid A} {a b : A} {m k : N} (e : a ≈ b) (hm : LeC s a m) (hk : LeC s b k) : m = k := by
  obtain ⟨⟨x, x1, rfl⟩, x2⟩ := hm; obtain ⟨⟨y, y1, rfl⟩, y2⟩ := hk
  exact le_antisymm (x2 y (s.trans y1 (s.symm e))) (y2 x (s.trans x1 e))
/-- Quotients by a definable equivalence. -/
noncomputable def Cd.quot : Cd (Quotient s) where
  el q := Classical.choose (leC_ex s h (Classical.choose (Quotient.exists_rep q)))
  inj {p q} e := by
    have hp := Classical.choose_spec (leC_ex s h (Classical.choose (Quotient.exists_rep p)))
    have hq := Classical.choose_spec (leC_ex s h (Classical.choose (Quotient.exists_rep q)))
    rw [e] at hp
    obtain ⟨x, x1, x2⟩ := hp.1; obtain ⟨y, y1, y2⟩ := hq.1
    obtain rfl := Cd.inj (x2.trans y2.symm)
    rw [← Classical.choose_spec (Quotient.exists_rep p), ← Classical.choose_spec (Quotient.exists_rep q)]
    exact Quotient.sound (s.trans (s.symm x1) y1)
  dom := by
    have d := dLeC s h
    have : Dp fun m : N => ∃ a : A, LeC s a m := by pdf
    refine D.congr this.on fun v => ⟨?_, ?_⟩
    · rintro ⟨q, e⟩
      exact ⟨_, e ▸ Classical.choose_spec (leC_ex s h (Classical.choose (Quotient.exists_rep q)))⟩
    · rintro ⟨a, k⟩
      refine ⟨Quotient.mk s a, ?_⟩
      exact LeC.uniq (Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk s a))))
        (Classical.choose_spec (leC_ex s h _)) k
theorem Df.quot : @Df _ A (Quotient s) _ (Cd.quot s h) (Quotient.mk s) := by
  letI := Cd.quot s h
  have d := dLeC s h; have de := Df.el (A := Quotient s)
  refine Df.of_graph (R := fun a q => LeC s a (Cd.el q)) (by pdf) fun a q => ?_
  have hq := Classical.choose_spec (leC_ex s h (Classical.choose (Quotient.exists_rep q)))
  constructor
  · rintro rfl
    have e : a ≈ Classical.choose (Quotient.exists_rep (Quotient.mk s a)) :=
      s.symm (Quotient.exact (Classical.choose_spec (Quotient.exists_rep (Quotient.mk s a))))
    obtain ⟨m, hm⟩ := leC_ex s h a
    have := hm.uniq e hq
    rw [this] at hm; exact hm
  · intro k
    obtain ⟨x, x1, x2⟩ := hq.1; obtain ⟨y, y1, y2⟩ := k.1
    obtain rfl := Cd.inj (x2.trans y2.symm)
    rw [← Classical.choose_spec (Quotient.exists_rep q)]
    exact Quotient.sound (s.trans (s.symm y1) x1)
end
end PAProof
