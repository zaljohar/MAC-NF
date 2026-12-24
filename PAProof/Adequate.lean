import PAProof.MacNF
import ExactMac.Theory

/-!
# The two sentences at the ordinary numbers

Here every property of numbers is available for induction (`G.full`). Then
"Mac is consistent" and "NF is consistent", in the sense of the model, are the
ordinary statements.
-/

namespace PAProof
open StrictHomogeneity StrictHomogeneity.BoundedBoffa StrictHomogeneity.MacLane DefinableMaps CoherentTagged
variable [G : Gnd] (fu : G.full)
include fu
theorem any {A : Type} [Cd A] (P : A → Prop) : Dp P := .inl fu
theorem anyF {A B : Type} [Cd A] [Cd B] (f : A → B) : Df f := .inl fu
theorem all_nm (x : N) : ∃ k : ℕ, x = nm k :=
  ind (P := fun x => ∃ k : ℕ, x = nm k) (any fu _) ⟨0, rfl⟩ (fun _ ⟨k, h⟩ => ⟨k+1, by rw [h]; rfl⟩) x
theorem wf : WellFounded fun a b : N => a < b :=
  ⟨fun a => sind (P := Acc fun a b : N => a < b) (any fu _) (fun a h => ⟨a, h⟩) a⟩

section
variable {K : Type} [Cd K] (k0 : K) (E : K → K → Prop)
/-- Full truth in any structure. -/
theorem full_truth : ∃ D, Truth Fml0 k0 E D := by
  let F : (a : N) → ((b : N) → b < a → N → Prop) → N → Prop := fun a D w =>
    (∃ i j, a = At 1 i j ∧ va k0 w i = va k0 w j) ∨ (∃ i j, a = At 2 i j ∧ E (va k0 w i) (va k0 w j)) ∨
    (∃ b c, a = Imp b c ∧ ∃ (h : b < a) (k : c < a), D b h w → D c k w) ∨ ∃ b, a = All b ∧ ∃ h : b < a, ∀ x : K, D b h (pr (cd x) w)
  let D := (wf fu).fix F
  have e : ∀ a w, D a w ↔ F a (fun b _ => D b) w := fun a w => iff_of_eq (congrFun ((wf fu).fix_eq F a) w)
  have ai : ∀ {r i j i' j'}, At r i j = At r i' j' → i = i' ∧ j = j' := fun h => pr_inj (tg_inj.mp h).2
  refine ⟨D, any fu _, fun w h => ?_, fun i j w _ => ?_, fun i j w _ => ?_, fun a b w _ => ?_, fun a w _ => ?_⟩
  · rcases (e _ w).mp h with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩
    · exact tgn (by decide) h
    · exact tgn (by decide) h
    · exact Bot_ne_Imp h
    · exact Bot_ne_All h
  · rw [e]; constructor
    · rintro (⟨_, _, h, k⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩)
      · obtain ⟨rfl, rfl⟩ := ai h; exact k
      · exact (tgn (by decide) h).elim
      · exact (At_ne_Imp (by decide) h).elim
      · exact (At_ne_All (by decide) h).elim
    · exact fun h => .inl ⟨_, _, rfl, h⟩
  · rw [e]; constructor
    · rintro (⟨_, _, h, _⟩ | ⟨_, _, h, k⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _⟩)
      · exact (tgn (by decide) h).elim
      · obtain ⟨rfl, rfl⟩ := ai h; exact k
      · exact (At_ne_Imp (by decide) h).elim
      · exact (At_ne_All (by decide) h).elim
    · exact fun h => .inr (.inl ⟨_, _, rfl, h⟩)
  · rw [e]; constructor
    · rintro (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _, _, k⟩ | ⟨_, h, _⟩)
      · exact (At_ne_Imp (by decide) h.symm).elim
      · exact (At_ne_Imp (by decide) h.symm).elim
      · obtain ⟨rfl, rfl⟩ := Imp_inj h; exact k
      · exact (Imp_ne_All h).elim
    · exact fun h => .inr (.inr (.inl ⟨_, _, rfl, lt_Imp1 _ _, lt_Imp2 _ _, h⟩))
  · rw [e]; constructor
    · rintro (⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h, _, k⟩)
      · exact (At_ne_All (by decide) h.symm).elim
      · exact (At_ne_All (by decide) h.symm).elim
      · exact (Imp_ne_All h.symm).elim
      · obtain rfl := All_inj h; exact k
    · exact fun h => .inr (.inr (.inr ⟨_, rfl, lt_All _, h⟩))
end

/-! ## Reading a code as an actual formula -/
omit fu in
/-- The class C of formulas with types, and what a list says about a variable. -/
structure Cl (C : ∀ {n : ℕ}, Fml Empty n → (Fin n → ℤ) → Prop) (L : N → N → ℤ → Prop) : Prop where
  bot : ∀ ρ : Fin 0 → ℤ, C (.bot : Fml Empty 0) ρ
  imp : ∀ {n} {φ ψ : Fml Empty n} {ρ}, C φ ρ → C ψ ρ → C (.imp φ ψ) ρ
  ren : ∀ {n m} {φ : Fml Empty n} {ρ} (g : Fin n → Fin m) (τ : Fin m → ℤ), C φ ρ → (∀ i, τ (g i) = ρ i) → C (φ.rename g) τ

section
variable {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth Fml0 k0 E D)
variable {C : ∀ {n : ℕ}, Fml Empty n → (Fin n → ℤ) → Prop} {L : N → N → ℤ → Prop}
/-- The code b means an actual formula of the class. -/
def Rd (k0 : K) (E : K → K → Prop) (D : N → N → Prop) (C : ∀ {n : ℕ}, Fml Empty n → (Fin n → ℤ) → Prop) (L : N → N → ℤ → Prop) (b τ : N) : Prop :=
  ∃ (n : ℕ) (φ : Fml Empty n) (f : Fin n → N) (ρ : Fin n → ℤ), C φ ρ ∧ (∀ i, L τ (f i) (ρ i)) ∧
    ∀ w, D b w ↔ φ.eval E Empty.elim fun i => va k0 w (f i)
omit fu
include t
theorem Rd.bot (c : Cl @C L) (τ : N) : Rd k0 E D @C L Bot τ :=
  ⟨0, .bot, Fin.elim0, Fin.elim0, c.bot _, fun i => i.elim0, fun w => iff_of_false (t.bot w) id⟩
theorem Rd.imp (c : Cl @C L) {a b τ : N} (fa : Fml0 a) (fb : Fml0 b) (h : Rd k0 E D @C L a τ) (k : Rd k0 E D @C L b τ) :
    Rd k0 E D @C L (Imp a b) τ := by
  obtain ⟨n, φ, f, ρ, h1, h2, h3⟩ := h
  obtain ⟨m, ψ, g, σ, k1, k2, k3⟩ := k
  refine ⟨n + m, .imp (φ.rename (Fin.castAdd m)) (ψ.rename (Fin.natAdd n)), Fin.addCases f g, Fin.addCases ρ σ,
    c.imp (c.ren _ _ h1 fun i => by simp) (c.ren _ _ k1 fun i => by simp), fun i => ?_, fun w => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using h2 i
    · simpa using k2 i
  · rw [t.imp _ _ _ (fo_imp fa fb), h3, k3]
    refine imp_congr ?_ ?_
    · rw [Fml.eval_rename]; refine iff_of_eq (congrArg _ (funext fun i => by simp))
    · rw [Fml.eval_rename]; refine iff_of_eq (congrArg _ (funext fun i => by simp))
omit t in
/-- Bind the variable 0. -/
theorem Rd.abs (c : Cl @C L) {a d τ : N} {s : ℤ} (l0 : ∀ r, L (pr d τ) 0 r → r = s) (l1 : ∀ j r, L (pr d τ) (j+1) r → L τ j r)
    (h : Rd k0 E D @C L a (pr d τ)) : ∃ (m : ℕ) (ψ : Fml Empty (m+1)) (f : Fin m → N) (ρ : Fin m → ℤ),
      C ψ (Fin.snoc ρ s) ∧ (∀ i, L τ (f i) (ρ i)) ∧
      ∀ (x : K) w, D a (pr (cd x) w) ↔ ψ.eval E Empty.elim (Fin.snoc (fun i => va k0 w (f i)) x) := by
  classical
  obtain ⟨n, φ, f, ρ, h1, h2, h3⟩ := h
  let A := {k // f k ≠ 0}
  let e := Fintype.equivFin A
  have p : ∀ k : A, ∃ j, f k.1 = j + 1 := fun k => (cases (f k.1)).resolve_left k.2
  choose j hj using p
  let g : Fin n → Fin (Fintype.card A + 1) := fun k => if h : f k ≠ 0 then (e ⟨k, h⟩).castSucc else Fin.last _
  refine ⟨_, φ.rename g, fun i => j (e.symm i), fun i => ρ (e.symm i).1, c.ren _ _ h1 fun k => ?_, fun i => ?_, fun x w => ?_⟩
  · by_cases h : f k ≠ 0
    · simp [g, h]
    · have h' : f k = 0 := not_not.mp h
      have := h2 k; rw [h'] at this
      simp [g, h', l0 _ this]
  · have := h2 (e.symm i).1; rw [hj] at this; exact l1 _ _ this
  · rw [h3, Fml.eval_rename]
    refine iff_of_eq (congrArg _ (funext fun k => ?_))
    by_cases h : f k ≠ 0
    · simp only [Function.comp, g, h, ne_eq, not_false_eq_true, dite_true, Fin.snoc_castSucc, Equiv.symm_apply_apply]
      have := hj ⟨k, h⟩
      exact (congrArg (va k0 _) this).trans (va_S k0 _ _ _)
    · have h' : f k = 0 := not_not.mp h
      simp [g, h']
end

omit fu in
theorem clSt : Cl (fun {_} φ ρ => Typed none φ ρ) (fun τ i r => ∃ k : ℕ, r = k ∧ look τ i = nm k + 1) :=
  ⟨fun _ => trivial, fun h k => ⟨h, k⟩, fun g τ h k => typed_rename h g τ k⟩
omit fu in
theorem clDl : Cl (fun {_} φ _ => Delta0 φ) (fun τ i r => r = 0 ∧ look τ i = 1) :=
  ⟨fun _ => .bot, fun h k => .imp h k, fun g _ h _ => h.rename g⟩

section
variable {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth Fml0 k0 E D)
include t
theorem st_read {b τ : N} (h : St b τ) :
    Rd k0 E D (fun {_} φ ρ => Typed none φ ρ) (fun τ i r => ∃ k : ℕ, r = k ∧ look τ i = nm k + 1) b τ := by
  refine (St.ind (P := fun b τ => Fml0 b ∧ Rd k0 E D (fun {_} φ ρ => Typed none φ ρ) (fun τ i r => ∃ k : ℕ, r = k ∧ look τ i = nm k + 1) b τ)
    (any fu _) ?_ ?_ ?_ ?_ ?_ h).2
  · exact fun τ => ⟨fo_bot, Rd.bot t clSt τ⟩
  · intro i j τ s hi hj
    obtain ⟨k, rfl⟩ := all_nm fu s
    refine ⟨fo_eq _ _, 2, .equal (.var 0) (.var 1), ![i, j], fun _ => k, rfl, fun x => ⟨k, rfl, ?_⟩, fun w => t.eq _ _ _ (fo_eq _ _)⟩
    fin_cases x; exacts [hi, hj]
  · intro i j τ s hi hj
    obtain ⟨k, rfl⟩ := all_nm fu s
    refine ⟨fo_at _ _, 2, .mem (.var 0) (.var 1), ![i, j], ![k, k+1], ?_, fun x => ?_, fun w => t.mem _ _ _ (fo_at _ _)⟩
    · simp [Typed, Atom.level]
    · fin_cases x
      · exact ⟨k, rfl, hi⟩
      · exact ⟨k+1, by simp, hj⟩
  · exact fun a b τ h k => ⟨fo_imp h.1 k.1, Rd.imp t clSt h.1 k.1 h.2 k.2⟩
  · rintro a τ s ⟨fa, h⟩
    obtain ⟨k, rfl⟩ := all_nm fu s
    obtain ⟨m, ψ, f, ρ, h1, h2, h3⟩ := Rd.abs (s := (k : ℤ)) clSt (fun r ⟨i, e, h⟩ => by
      rw [look_z] at h; rw [e, nm_inj (add_right_cancel h)]) (fun j r h => by rwa [look_S] at h) h
    exact ⟨fo_all fa, m, .all ψ, f, ρ, ⟨k, trivial, h1⟩, h2, fun w => (t.all _ _ (fo_all fa)).trans (forall_congr' fun x => h3 x w)⟩
theorem dl_read {b τ : N} (h : Dl b τ) :
    Rd k0 E D (fun {_} φ _ => Delta0 φ) (fun τ i r => r = 0 ∧ look τ i = 1) b τ := by
  refine (Dl.ind (P := fun b τ => Fml0 b ∧ Rd k0 E D (fun {_} φ _ => Delta0 φ) (fun τ i r => r = 0 ∧ look τ i = 1) b τ)
    (any fu _) ?_ ?_ ?_ ?_ ?_ h).2
  · exact fun τ => ⟨fo_bot, Rd.bot t clDl τ⟩
  · intro i j τ hi hj
    refine ⟨fo_eq _ _, 2, .equal (.var 0) (.var 1), ![i, j], fun _ => 0, .equal _ _, fun x => ⟨rfl, ?_⟩, fun w => t.eq _ _ _ (fo_eq _ _)⟩
    fin_cases x; exacts [hi, hj]
  · intro i j τ hi hj
    refine ⟨fo_at _ _, 2, .mem (.var 0) (.var 1), ![i, j], fun _ => 0, .mem _ _, fun x => ⟨rfl, ?_⟩, fun w => t.mem _ _ _ (fo_at _ _)⟩
    fin_cases x; exacts [hi, hj]
  · exact fun a b τ h k => ⟨fo_imp h.1 k.1, Rd.imp t clDl h.1 k.1 h.2 k.2⟩
  · rintro i a τ hi ⟨fa, h⟩
    obtain ⟨m, ψ, f, ρ, h1, h2, h3⟩ := Rd.abs (s := 0) clDl (fun r h => h.1) (fun j r h => by rwa [look_S] at h) h
    have f1 := fo_imp (fo_at 0 (i+1)) fa
    refine ⟨fo_all f1, m+1, .all (.imp (.mem (.var (Fin.last (m+1))) ((Atom.var (Fin.last m)).rename Fin.castSucc)) (ψ.rename (extend Fin.castSucc))),
      Fin.snoc (α := fun _ => N) f i, fun _ => 0, .ball _ (h1.rename _), fun x => ⟨rfl, ?_⟩, fun w => ?_⟩
    · refine Fin.lastCases ?_ (fun x => ?_) x
      · simpa using hi
      · simpa using (h2 x).2
    · refine (t.all _ _ (fo_all f1)).trans (forall_congr' fun x => (t.imp _ _ _ f1).trans (imp_congr ?_ ?_))
      · rw [t.mem _ _ _ (fo_at _ _), va_z, va_S]
        simp [Fml.eval, Atom.eval, Atom.rename]
      · rw [h3, Fml.eval_rename]
        refine iff_of_eq (congrArg _ (funext fun y => ?_))
        refine Fin.lastCases ?_ (fun y => ?_) y
        · simp [extend_last]
        · simp [extend_castSucc]
end

/-! ## Consistent theories are consistent in the sense of the numbers -/
section
variable {K : Type} [Cd K] (k0 : K) {E : K → K → Prop}
include k0
theorem con_of_nf (h : NFModel E) : Con Fml0 AxNF := by
  obtain ⟨D, t⟩ := full_truth fu k0 E
  refine sound cFo t dNF fun a ha => ?_
  rcases axNF_iff.mp ha with rfl | ⟨b, s, τ, rfl, st⟩
  · refine ⟨fo_code _, fun w => (t.sen cFo _ (fo_code _) w).mpr (ext_eval.mpr h.extensionality)⟩
  · have fb := st.fo
    refine ⟨fo_ex (fo_all (fo_iff (fo_at 0 (nm 1)) fb)), fun w => ?_⟩
    obtain ⟨k, rfl⟩ := all_nm fu s
    obtain ⟨m, ψ, f, ρ, h1, h2, h3⟩ := Rd.abs (s := (k : ℤ)) clSt (fun r ⟨i, e, h⟩ => by
      rw [look_z] at h; rw [e, nm_inj (add_right_cancel h)]) (fun j r h => by rwa [look_S] at h) (st_read fu t st)
    have p : ∀ i, ∃ j, f i = j + 1 := fun i => (cases (f i)).resolve_left fun e => by
      obtain ⟨k, _, h⟩ := h2 i; rw [e, look_z] at h; exact absurd h (lt_succ.mpr (zero_le' _)).ne
    choose g hg using p
    obtain ⟨X, hX⟩ := h.comprehension m ψ ⟨_, h1⟩ fun i => va k0 w (g i)
    refine (t.cmp fb).mpr ⟨X, fun x => (hX x).trans ((h3 x _).trans ?_).symm⟩
    simp only [hg, va_S]
theorem con_of_mac (h : BaseProperties E) : Con Fml0 AxMac := by
  obtain ⟨D, t⟩ := full_truth fu k0 E
  refine sound cFo t dMac fun a ha => ?_
  rcases axMac_iff.mp ha with ⟨σ, hσ, rfl⟩ | ⟨b, τ, rfl, st⟩
  · refine ⟨fo_code _, fun w => (t.sen cFo _ (fo_code _) w).mpr ?_⟩
    simp only [macL, List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [(eval_extensionality E).mpr h.ext, (eval_emptySentence E).mpr h.empty, eval_pairingSentence.mpr h.pair,
      eval_unionSentence.mpr h.union, (eval_powerSetSentence E).mpr h.power, ExactZF.eval_infinitySentence.mpr h.infinity,
      eval_foundationSentence.mpr h.foundation, (eval_transitiveContainmentSentence E).mpr h.transitive, (eval_rankSentence E).mpr h.rank]
  · have fb := st.fo
    refine ⟨fo_ex (fo_all (fo_iff (fo_at 0 (nm 1)) (fo_conj (fo_at 0 (nm 2)) fb))), fun w => ?_⟩
    obtain ⟨m, ψ, f, ρ, h1, h2, h3⟩ := Rd.abs (s := 0) clDl (fun r h => h.1) (fun j r h => by rwa [look_S] at h) (dl_read fu t st)
    have p : ∀ i, ∃ j, f i = j + 1 := fun i => (cases (f i)).resolve_left fun e => by
      have h := (h2 i).2; rw [e, look_z] at h; exact absurd (h.trans nm_one.symm) (nm_lt (i := 0) (j := 1) (by decide)).ne
    choose g hg using p
    obtain ⟨X, hX⟩ := h.separation m ψ h1 (va k0 w 0) fun i => va k0 w (g i)
    refine (t.spn fb).mpr ⟨X, fun x => (hX x).trans (and_congr Iff.rfl ((h3 x _).trans ?_).symm)⟩
    simp only [hg, va_S]
end
/-- A countable set is a coded type. -/
theorem cd_countable (K : Type) [Countable K] : Nonempty (Cd K) := by
  obtain ⟨f, hf⟩ := exists_injective_nat K
  exact ⟨⟨fun a => nm (f a), fun h => hf (nm_inj h), .inl fu⟩⟩
theorem mac_means : Con Fml0 AxMac ↔ Ground.Consistent ExactMac.Mac := by
  constructor
  · intro c
    obtain ⟨K, _, k0, E, D, t, ht⟩ := complete cFo dMac (fun a ha => by
      rcases axMac_iff.mp ha with ⟨σ, _, rfl⟩ | ⟨b, t, rfl, h⟩
      · exact fo_code σ
      · exact fo_ex (fo_all (fo_iff (fo_at _ _) (fo_conj (fo_at _ _) h.fo)))) c
    exact ExactMac.mac_iff.mpr ⟨K, E, ⟨k0⟩, mac_model t ht⟩
  · intro c
    letI : Countable WeakBoffa.NFLanguage.Symbols := StrictHomogeneity.MacLane.target_countable
    obtain ⟨D, hD⟩ := Ground.countable_model c
    obtain ⟨_⟩ := cd_countable fu D
    exact con_of_mac fu (Classical.arbitrary D) ((ExactMac.exact_mac D).mp inferInstance)
theorem nf_means : Con Fml0 AxNF ↔ Ground.Consistent WeakBoffa.NFTheory := by
  constructor
  · intro c
    obtain ⟨K, _, k0, E, D, t, ht⟩ := complete cFo dNF (fun a ha => by
      rcases axNF_iff.mp ha with rfl | ⟨b, s, t, rfl, h⟩
      · exact fo_code _
      · exact fo_ex (fo_all (fo_iff (fo_at _ _) h.fo))) c
    exact StrictHomogeneity.MacLane.target_consistency_iff.mpr (WeakBoffa.nf_satisfiable (nf_model t ht))
  · intro c
    letI : Countable WeakBoffa.NFLanguage.Symbols := StrictHomogeneity.MacLane.target_countable
    obtain ⟨D, hD⟩ := Ground.countable_model c
    obtain ⟨_⟩ := cd_countable fu D
    obtain ⟨h1, h2⟩ := (SemanticTests.exact_target D).mp inferInstance
    exact con_of_nf fu (Classical.arbitrary D) ⟨inferInstance, h1, h2⟩
end PAProof
