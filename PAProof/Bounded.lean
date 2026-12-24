import PAProof.Strat

/-! # Bounded formulas in the sense of N, and a few more quantifiers -/

namespace PAProof
section
open Ex
variable [G : Gnd]

def bd (a : Ex) : Ex := .p (.n 7) a
def bdR : List Rl := [
  ⟨bd bot, [], []⟩,
  ⟨bd (eqv (X 0) (X 1)), [], []⟩,
  ⟨bd (mem (X 0) (X 1)), [], []⟩,
  ⟨bd (imp (X 0) (X 1)), [bd (X 0), bd (X 1)], []⟩,
  ⟨bd (all (imp (mem (.n 0) (.s (X 0))) (X 1))), [bd (X 1)], []⟩]
theorem bd_ok : ∀ r ∈ bdR, r.ok = true := by decide
def B0 (a : N) : Prop := Off bdR (tg 7 a)
theorem dB0 : Dp B0 := by have := dOff bd_ok; unfold B0; pdf
theorem b_bot : B0 Bot := Off.rule (r := bdR[0]) (by simp [bdR]) rfl (vl []) rfl trivial
theorem b_eq (i j : N) : B0 (At 1 i j) := Off.rule (r := bdR[1]) (by simp [bdR]) rfl (vl [i, j]) rfl trivial
theorem b_at (i j : N) : B0 (At 2 i j) := Off.rule (r := bdR[2]) (by simp [bdR]) rfl (vl [i, j]) rfl trivial
theorem b_imp {a b : N} (h : B0 a) (k : B0 b) : B0 (Imp a b) :=
  Off.rule (r := bdR[3]) (by simp [bdR]) rfl (vl [a, b]) rfl (And.intro h (And.intro k trivial))
theorem b_all {i a : N} (h : B0 a) : B0 (All (Imp (At 2 0 (i+1)) a)) :=
  Off.rule (r := bdR[4]) (by simp [bdR]) rfl (vl [i, a]) rfl (And.intro h trivial)
theorem B0.inv {a : N} (h : B0 a) : a = Bot ∨ (∃ i j, a = At 1 i j) ∨ (∃ i j, a = At 2 i j) ∨
    (∃ b c, a = Imp b c ∧ B0 b ∧ B0 c) ∨ ∃ i b, a = All (Imp (At 2 0 (i+1)) b) ∧ B0 b := by
  obtain ⟨r, hr, w, e, hp⟩ := Off.inv bd_ok h
  have hp := AllL.of hp
  simp only [bdR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact .inl (tg_inj.mp (show tg 7 Bot = tg 7 a from e)).2.symm
  · exact .inr (.inl ⟨w 0, w 1, (tg_inj.mp (show tg 7 (At 1 (w 0) (w 1)) = tg 7 a from e)).2.symm⟩)
  · exact .inr (.inr (.inl ⟨w 0, w 1, (tg_inj.mp (show tg 7 (At 2 (w 0) (w 1)) = tg 7 a from e)).2.symm⟩))
  · exact .inr (.inr (.inr (.inl ⟨w 0, w 1, (tg_inj.mp (show tg 7 (Imp (w 0) (w 1)) = tg 7 a from e)).2.symm, hp.1, hp.2.1⟩)))
  · exact .inr (.inr (.inr (.inr ⟨w 0, w 1, (tg_inj.mp (show tg 7 (All (Imp (At 2 0 (w 0 + 1)) (w 1))) = tg 7 a from e)).2.symm, hp.1⟩)))
end
variable [G : Gnd]
theorem cB0 : Cls B0 := by
  refine ⟨dB0, b_eq _ _, b_at _ _, fun a h => ?_⟩
  rcases h.inv with h | h | h | h | ⟨i, b, rfl, k⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr ⟨_, rfl, b_imp (b_at _ _) k⟩)))
/-- Induction on bounded formulas. -/
theorem B0.ind {P : N → Prop} (dP : Dp P) (bot : P Bot) (eq : ∀ i j, P (At 1 i j)) (mem : ∀ i j, P (At 2 i j))
    (imp : ∀ a b, P a → P b → P (Imp a b)) (all : ∀ i a, P a → P (All (Imp (At 2 0 (i+1)) a))) {a : N} (h : B0 a) : P a := by
  have dB := dB0
  refine sind (P := fun a => B0 a → P a) (by pdf) (fun a ih h => ?_) a h
  rcases h.inv with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨b, c, rfl, h, k⟩ | ⟨i, b, rfl, k⟩
  · exact bot
  · exact eq i j
  · exact mem i j
  · exact imp b c (ih b (lt_Imp1 _ _) h) (ih c (lt_Imp2 _ _) k)
  · exact all i b (ih b ((lt_Imp2 _ _).trans (lt_All _)) k)
theorem B0.fo {a : N} (h : B0 a) : Fml0 a := by
  have := dFo
  exact B0.ind (P := Fml0) (by pdf) fo_bot fo_eq fo_at (fun _ _ => fo_imp) (fun _ _ h => fo_all (fo_imp (fo_at _ _) h)) h
theorem Dl.b0 {a t : N} (h : Dl a t) : B0 a := by
  have := dB0
  exact Dl.ind (P := fun a _ => B0 a) (by pdf) (fun _ => b_bot) (fun _ _ _ _ _ => b_eq _ _)
    (fun _ _ _ _ _ => b_at _ _) (fun _ _ _ => b_imp) (fun _ _ _ _ h => b_all h) h

/-- n more signs on top of a class. -/
def Tw (F : N → Prop) : ℕ → N → Prop
  | 0 => F
  | n+1 => Up (Tw F n)
section
variable {F : N → Prop}
theorem tw_mono (n k a) (h : Tw F n a) : Tw F (n + k) a := by
  induction k with
  | zero => exact h
  | succ k ih => exact .inl ih
theorem tw_le {n k a} (l : n ≤ k) (h : Tw F n a) : Tw F k a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l; exact tw_mono n d a h
theorem tw_fo (hF : ∀ a, F a → Fml0 a) : ∀ n a, Tw F n a → Fml0 a
  | 0, a, h => hF a h
  | n+1, _, h => by
    rcases h with h | ⟨b, c, rfl, h, k⟩ | ⟨b, rfl, h⟩
    exacts [tw_fo hF n _ h, fo_imp (tw_fo hF n _ h) (tw_fo hF n _ k), fo_all (tw_fo hF n _ h)]
theorem cTw (hF : Cls F) : ∀ n, Cls (Tw F n)
  | 0 => hF
  | n+1 => by
    have c := cTw hF n; have d := c.d
    refine ⟨show Dp fun a => Up (Tw F n) a by unfold Up; pdf, .inl c.at1, .inl c.at2, fun a h => ?_⟩
    rcases h with h | ⟨b, e, rfl, h, k⟩ | ⟨b, rfl, h⟩
    · rcases c.cs a h with h | h | h | ⟨b, e, h, k, k'⟩ | ⟨b, h, k⟩
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl ⟨b, e, h, .inl k, .inl k'⟩))),
        .inr (.inr (.inr (.inr ⟨b, h, .inl k⟩)))]
    · exact .inr (.inr (.inr (.inl ⟨b, e, rfl, .inl h, .inl k⟩)))
    · exact .inr (.inr (.inr (.inr ⟨b, rfl, .inl h⟩)))
theorem tw_low (hF : ∀ a, F a → Fml0 a) (h0 : F Bot) (h1 : ∀ i j, F (At 1 i j)) (h2 : ∀ i j, F (At 2 i j)) (n : ℕ) :
    Low Fml0 (Tw F n) := ⟨tw_fo hF n, fun _ => tw_le (Nat.zero_le n) h0,
  fun i j _ => tw_le (Nat.zero_le n) (h1 i j), fun i j _ => tw_le (Nat.zero_le n) (h2 i j)⟩
open StrictHomogeneity in
theorem tw_code (h0 : F Bot) (h1 : ∀ i j, F (At 1 i j)) (h2 : ∀ i j, F (At 2 i j)) :
    ∀ {n} (φ : Fml Empty n), ∃ d, Tw F d (code φ)
  | _, .bot => ⟨0, h0⟩
  | _, .equal a b => ⟨0, by rw [code_eq]; exact h1 _ _⟩
  | _, .mem a b => ⟨0, by rw [code_mem]; exact h2 _ _⟩
  | _, .imp a b => by
    obtain ⟨c, h⟩ := tw_code h0 h1 h2 a; obtain ⟨d, k⟩ := tw_code h0 h1 h2 b
    exact ⟨max c d + 1, .inr (.inl ⟨_, _, code_imp a b, tw_le (le_max_left _ _) h, tw_le (le_max_right _ _) k⟩)⟩
  | _, .all a => by obtain ⟨c, h⟩ := tw_code h0 h1 h2 a; exact ⟨c + 1, .inr (.inr ⟨_, code_all a, h⟩)⟩
theorem truthTw (hF : Cls F) {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (h : Truth F k0 E D) :
    ∀ n, ∃ D', Truth (Tw F n) k0 E D' ∧ ∀ a, F a → ∀ w, D' a w ↔ D a w
  | 0 => ⟨D, h, fun _ _ _ => Iff.rfl⟩
  | n+1 => by
    obtain ⟨D', h', e⟩ := truthTw hF h n
    obtain ⟨D2, h2, e2⟩ := raise (cTw hF n) (fun _ h => h) h'
    exact ⟨D2, h2, fun a ha w => (e2 a (tw_le (Nat.zero_le n) ha) w).trans (e a ha w)⟩
end
end PAProof
