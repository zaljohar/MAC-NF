import PAProof.Theories

/-!
# Actual formulas inside a model of PA

`code φ` is the number of an actual formula φ. A truth definition gives it its
usual meaning. A single actual sentence that holds in a definable structure is
consistent in the sense of the model.
-/

namespace PAProof
open StrictHomogeneity
variable [G : Gnd]

/-- Formulas, in the sense of N. -/
def Fml0 (a : N) : Prop := Off fmR (tg 6 a)
theorem fm_eq_fo {S A : List Rl} (g : Good S A) : Fm S A = Fml0 := by
  have okf : ∀ r ∈ fmR, r.ok = true := by decide
  have dO := dOff okf; have dT := dOff g.ok
  funext a
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · let Q : N → Prop := fun x => Off (Th S A) x ∧ ((∃ y, x = tg 6 y) → Off fmR x)
    refine (Der.ind (P := Q) (by dsimp only [Q]; pdf) ?_ h).2 ⟨a, rfl⟩
    rintro x (h | ⟨r, hr, w, e, hp, hg⟩)
    · exact h.elim
    refine ⟨Der.mk (.inr ⟨r, hr, w, e, fun p k => (hp p k).1, hg⟩), ?_⟩
    rintro ⟨y, rfl⟩
    rw [Ex.tag_val (g.no99 hr)] at e
    have hc := g.tag6 hr (tg_inj.mp e).1
    have key : ∀ r ∈ fmR, r.head.tag = 6 ∧ ∀ p ∈ r.prem, p.tag = 6 := by decide
    refine Der.rule hc w (by rw [Ex.tag_val (by rw [(key r hc).1]; decide)]; exact e) (fun p hq => (hp p hq).2 ⟨p.body.val w, ?_⟩) hg
    have := Ex.tag_val (e := p) (by rw [(key r hc).2 p hq]; decide) w
    rwa [(key r hc).2 p hq] at this
  · refine Der.ind (P := Off (Th S A)) dT ?_ h
    rintro x (h | ⟨r, hr, h⟩)
    · exact h.elim
    · exact Der.mk (.inr ⟨r, fm_mem g hr, h⟩)
theorem cFo : Cls Fml0 := fm_eq_fo nfGood ▸ cFm nfGood
theorem dFo : Dp Fml0 := cFo.d
theorem fo_bot : Fml0 Bot := fm_eq_fo nfGood ▸ fm_bot nfGood
theorem fo_eq (i j : N) : Fml0 (At 1 i j) := fm_eq_fo nfGood ▸ fm_eq nfGood i j
theorem fo_at (i j : N) : Fml0 (At 2 i j) := fm_eq_fo nfGood ▸ fm_at nfGood i j
theorem fo_imp {a b : N} (h : Fml0 a) (k : Fml0 b) : Fml0 (Imp a b) := by
  rw [← fm_eq_fo nfGood] at *; exact fm_imp nfGood h k
theorem fo_all {a : N} (h : Fml0 a) : Fml0 (All a) := by
  rw [← fm_eq_fo nfGood] at *; exact fm_all nfGood h

def AxNF : N → Prop := Ax stR nfAx
def AxMac : N → Prop := Ax dlR macAx
theorem dNF : Dp AxNF := dAx nfGood
theorem dMac : Dp AxMac := dAx macGood
theorem conNF_iff' : (N ⊨ conNF) ↔ Con Fml0 AxNF := by rw [conNF_iff, fm_eq_fo nfGood]; rfl
theorem conMac_iff' : (N ⊨ conMac) ↔ Con Fml0 AxMac := by rw [conMac_iff, fm_eq_fo macGood]; rfl

/-! ## Codes -/
def code {n : ℕ} (φ : Fml Empty n) : N := (Ex.ofF φ).val fun _ => 0
/-- The code of variable i. -/
def ix {n : ℕ} (i : Fin n) : N := nm (n - 1 - i)
def aix {n : ℕ} : Atom Empty n → N
  | .var i => ix i
  | .constant c => c.elim
theorem code_bot {n} : code (.bot : Fml Empty n) = Bot := rfl
theorem code_eq {n} (a b : Atom Empty n) : code (.equal a b) = At 1 (aix a) (aix b) := by
  rcases a with i | c <;> [skip; exact c.elim]
  rcases b with j | c <;> [skip; exact c.elim]
  rfl
theorem code_mem {n} (a b : Atom Empty n) : code (.mem a b) = At 2 (aix a) (aix b) := by
  rcases a with i | c <;> [skip; exact c.elim]
  rcases b with j | c <;> [skip; exact c.elim]
  rfl
theorem code_imp {n} (a b : Fml Empty n) : code (.imp a b) = Imp (code a) (code b) := rfl
theorem code_all {n} (a : Fml Empty (n+1)) : code (.all a) = All (code a) := rfl
theorem fo_code : ∀ {n} (φ : Fml Empty n), Fml0 (code φ)
  | _, .bot => fo_bot
  | _, .equal a b => by rw [code_eq]; exact fo_eq _ _
  | _, .mem a b => by rw [code_mem]; exact fo_at _ _
  | _, .imp a b => fo_imp (fo_code a) (fo_code b)
  | _, .all a => fo_all (fo_code a)
/-- The number of the list with these entries, the last variable first. -/
def lst {K : Type} [Cd K] : {n : ℕ} → (Fin n → K) → N
  | 0, _ => 0
  | n+1, v => pr (cd (v (Fin.last n))) (lst fun i => v i.castSucc)

section
variable {F : N → Prop} (hF : Cls F) {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop}
  (h : Truth F k0 E D)
theorem ix_last {n} : ix (Fin.last n) = 0 := by simp [ix, nm]
theorem ix_cast {n} (i : Fin n) : ix i.castSucc = ix i + 1 := by
  have : n + 1 - 1 - (i : ℕ) = (n - 1 - i) + 1 := by omega
  simp only [ix, Fin.val_castSucc, this]; rfl
theorem va_lst {n} (v : Fin n → K) (i : Fin n) : va k0 (lst v) (ix i) = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ix_last]; exact va_z k0 _ _
    · rw [ix_cast]; exact (va_S k0 _ _ _).trans (ih _ i)
include hF h
/-- An actual formula has its usual meaning. -/
theorem Truth.std : ∀ {n} (φ : Fml Empty n), F (code φ) → ∀ (w : N) (v : Fin n → K),
    (∀ i, va k0 w (ix i) = v i) → (D (code φ) w ↔ φ.eval E Empty.elim v)
  | _, .bot, _, w, _, _ => iff_of_false (h.bot w) id
  | _, .equal a b, f, w, v, e => by
    rcases a with i | c <;> [skip; exact c.elim]
    rcases b with j | c <;> [skip; exact c.elim]
    rw [code_eq] at *; rw [h.eq _ _ _ f]; simp only [aix, e]; rfl
  | _, .mem a b, f, w, v, e => by
    rcases a with i | c <;> [skip; exact c.elim]
    rcases b with j | c <;> [skip; exact c.elim]
    rw [code_mem] at *; rw [h.mem _ _ _ f]; simp only [aix, e]; rfl
  | _, .imp a b, f, w, v, e => by
    rw [code_imp] at *
    rw [h.imp _ _ _ f, Truth.std a (hF.imp f).1 w v e, Truth.std b (hF.imp f).2 w v e]; rfl
  | n, .all a, f, w, v, e => by
    rw [code_all] at *
    rw [h.all _ _ f]
    refine forall_congr' fun x => Truth.std a (hF.all f) _ _ fun i => ?_
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ix_last, va_z]; simp
    · rw [ix_cast, va_S, e]; simp
theorem Truth.sen (σ : Fml Empty 0) (f : F (code σ)) (w : N) :
    D (code σ) w ↔ σ.eval E Empty.elim Fin.elim0 := h.std hF σ f w _ fun i => i.elim0
end

/-! ## One actual sentence -/
/-- Formulas with at most n nested signs. -/
def Fd : ℕ → N → Prop
  | 0, a => a = Bot ∨ (∃ i j, a = At 1 i j) ∨ ∃ i j, a = At 2 i j
  | n+1, a => Up (Fd n) a
theorem fd_fo : ∀ n a, Fd n a → Fml0 a
  | 0, _, h => by
    rcases h with rfl | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩
    exacts [fo_bot, fo_eq _ _, fo_at _ _]
  | n+1, _, h => by
    rcases h with h | ⟨b, c, rfl, h, k⟩ | ⟨b, rfl, h⟩
    exacts [fd_fo n _ h, fo_imp (fd_fo n _ h) (fd_fo n _ k), fo_all (fd_fo n _ h)]
theorem fd_mono (n k a) (h : Fd n a) : Fd (n + k) a := by
  induction k with
  | zero => exact h
  | succ k ih => exact .inl ih
theorem cFd : ∀ n, Cls (Fd n)
  | 0 => ⟨show Dp fun a => a = Bot ∨ (∃ i j, a = At 1 i j) ∨ ∃ i j, a = At 2 i j by pdf, .inr (.inl ⟨_, _, rfl⟩), .inr (.inr ⟨_, _, rfl⟩), fun a h => by
      rcases h with h | h | h
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h))]⟩
  | n+1 => by
    have c := cFd n; have d := c.d
    refine ⟨show Dp fun a => Up (Fd n) a by unfold Up; pdf, .inl c.at1, .inl c.at2, fun a h => ?_⟩
    rcases h with h | ⟨b, e, rfl, h, k⟩ | ⟨b, rfl, h⟩
    · rcases c.cs a h with h | h | h | ⟨b, e, h, k, k'⟩ | ⟨b, h, k⟩
      exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h)), .inr (.inr (.inr (.inl ⟨b, e, h, .inl k, .inl k'⟩))),
        .inr (.inr (.inr (.inr ⟨b, h, .inl k⟩)))]
    · exact .inr (.inr (.inr (.inl ⟨b, e, rfl, .inl h, .inl k⟩)))
    · exact .inr (.inr (.inr (.inr ⟨b, rfl, .inl h⟩)))
theorem fd_low : ∀ n, Low Fml0 (Fd n) := fun n => ⟨fd_fo n, fun _ => by
    have := fd_mono 0 n Bot (.inl rfl); rwa [Nat.zero_add] at this,
  fun i j _ => by have := fd_mono 0 n _ (.inr (.inl ⟨i, j, rfl⟩)); rwa [Nat.zero_add] at this,
  fun i j _ => by have := fd_mono 0 n _ (.inr (.inr ⟨i, j, rfl⟩)); rwa [Nat.zero_add] at this⟩
theorem fd_code : ∀ {n} (φ : Fml Empty n), ∃ d, Fd d (code φ)
  | _, .bot => ⟨0, .inl rfl⟩
  | _, .equal a b => ⟨0, .inr (.inl ⟨_, _, code_eq a b⟩)⟩
  | _, .mem a b => ⟨0, .inr (.inr ⟨_, _, code_mem a b⟩)⟩
  | _, .imp a b => by
    obtain ⟨c, h⟩ := fd_code a; obtain ⟨d, k⟩ := fd_code b
    exact ⟨c + d + 1, .inr (.inl ⟨_, _, code_imp a b, fd_mono c d _ h, by rw [Nat.add_comm]; exact fd_mono d c _ k⟩)⟩
  | _, .all a => by obtain ⟨c, h⟩ := fd_code a; exact ⟨c + 1, .inr (.inr ⟨_, code_all a, h⟩)⟩

section
variable {K : Type} [Cd K] (k0 : K) {E : K → K → Prop} (dE : Dp fun p : K × K => E p.1 p.2)
include dE k0
theorem truth0 : ∃ D, Truth (Fd 0) k0 E D := by
  have dv := Df.va0 k0
  let D : N → N → Prop := fun a w => (∃ i j, a = At 1 i j ∧ va k0 w i = va k0 w j) ∨
    ∃ i j, a = At 2 i j ∧ E (va k0 w i) (va k0 w j)
  have ai : ∀ {r i j i' j'}, At r i j = At r i' j' → i = i' ∧ j = j' := fun h => pr_inj (tg_inj.mp h).2
  have n12 : ∀ {r s i j i' j'}, r ≠ s → At r i j ≠ At s i' j' := fun h => tgn h
  have no : ∀ {a : N}, ¬ Fd 0 a → ∀ {P : Prop}, Fd 0 a → P := fun h _ k => (h k).elim
  refine ⟨D, by dsimp only [D]; pdf, ?_, ?_, ?_, fun a b w f => ?_, fun a w f => ?_⟩
  · rintro w (⟨i, j, e, _⟩ | ⟨i, j, e, _⟩) <;> exact tgn (by decide) e
  · intro i j w _
    constructor
    · rintro (⟨i', j', e, k⟩ | ⟨i', j', e, _⟩)
      · obtain ⟨rfl, rfl⟩ := ai e; exact k
      · exact (n12 (by decide) e).elim
    · exact fun k => .inl ⟨i, j, rfl, k⟩
  · intro i j w _
    constructor
    · rintro (⟨i', j', e, _⟩ | ⟨i', j', e, k⟩)
      · exact (n12 (by decide) e).elim
      · obtain ⟨rfl, rfl⟩ := ai e; exact k
    · exact fun k => .inr ⟨i, j, rfl, k⟩
  · rcases f with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ <;> exact (tgn (by decide) e).elim
  · rcases f with e | ⟨i, j, e⟩ | ⟨i, j, e⟩ <;> exact (tgn (by decide) e).elim
theorem truthN : ∀ n, ∃ D, Truth (Fd n) k0 E D
  | 0 => truth0 k0 dE
  | n+1 => by obtain ⟨D, h⟩ := truthN n; exact (raise (cFd n) (fun _ h => h) h).imp fun _ h => h.1
/-- An actual sentence true in a definable structure is consistent. -/
theorem std_con (σ : Fml Empty 0) (h : σ.eval E Empty.elim Fin.elim0) : Con Fml0 fun a => a = code σ := by
  obtain ⟨n, hn⟩ := fd_code (G := G) σ
  obtain ⟨D, t⟩ := truthN k0 dE n
  refine consistent cFo (cFd n) (fd_low n) (by pdf) t ?_
  rintro a rfl
  exact ⟨hn, fun w => (t.sen (cFd n) σ hn w).mpr h⟩
end

/-- The reading of a consistent sentence. -/
theorem std_model {σ : Fml Empty 0} (h : Con Fml0 fun a => a = code σ) :
    ∃ (K : Type) (_ : Cd K) (k0 : K) (E : K → K → Prop) (D : N → N → Prop),
      Truth Fml0 k0 E D ∧ σ.eval E Empty.elim Fin.elim0 := by
  obtain ⟨K, c, k0, E, D, t, ht⟩ := complete cFo (T := fun a => a = code σ) (by pdf) (by rintro a rfl; exact fo_code σ) h
  exact ⟨K, c, k0, E, D, t, (t.sen cFo σ (fo_code σ) 0).mp (ht _ rfl 0)⟩
theorem Truth.dE {F : N → Prop} (hF : Cls F) {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop}
    (h : Truth F k0 E D) : Dp fun p : K × K => E p.1 p.2 := by
  have := h.d
  refine Dp.congr (P := fun p : K × K => D (At 2 0 (nm 1)) (pr (cd p.1) (pr (cd p.2) 0))) (by pdf) fun p => ?_
  rw [h.mem _ _ _ hF.at2, nm1]; simp
end PAProof
