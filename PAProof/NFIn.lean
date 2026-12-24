import PAProof.Strat
import BoffaF.OriginalNF
import ExactMac.Typed.Rank

/-!
# Stratified comprehension for actual formulas

Every stratified formula is also stratified in the sense of N. So a model of
NF in the sense of N is a model of NF.
-/

namespace PAProof
open StrictHomogeneity StrictHomogeneity.BoundedBoffa DefinableMaps
variable [G : Gnd]

/-- A list of standard numbers, the last entry first. -/
def tls : {n : ℕ} → (Fin n → ℕ) → N
  | 0, _ => 0
  | n+1, v => pr (nm (v (Fin.last n))) (tls fun i => v i.castSucc)

section
variable {S A : List Rl}
theorem core_mem {r : Rl} (h : r ∈ core) : r ∈ Th S A := by simp [Th, h]
theorem off_tls {n} (v : Fin n → ℕ) (i : Fin n) : Off (Th S A) (tg 0 (pr (tls v) (pr (ix i) (nm (v i))))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [ix_last]
      exact Off.rule (r := core[1]) (core_mem (by simp [core])) rfl (vl [nm (v (Fin.last n)), tls fun i => v i.castSucc]) rfl trivial
    · rw [ix_cast]
      exact Off.rule (r := core[2]) (core_mem (by simp [core])) rfl
        (vl [nm (v (Fin.last n)), tls fun i => v i.castSucc, ix i, nm (v i.castSucc)]) rfl
        (And.intro (ih (fun i => v i.castSucc) i) trivial)
end

theorem st_mem {r : Rl} (h : r ∈ stR) : r ∈ Th stR nfAx := by simp [Th, h]
theorem dl_mem {r : Rl} (h : r ∈ dlR) : r ∈ Th dlR macAx := by simp [Th, h]

theorem st_code {n : ℕ} (φ : Fml Empty n) : ∀ {ρ : Fin n → ℤ}, StrictHomogeneity.Typed none φ ρ →
    ∃ b : ℤ, ∀ c ≥ b, ∀ (m : ℕ) (g : Fin n → Fin m) (v : Fin m → ℕ),
      (∀ i, 0 ≤ ρ i + c ∧ v (g i) = (ρ i + c).toNat + 1) → St (code (φ.rename g)) (tls v) := by
  induction φ with
  | bot => exact fun _ => ⟨0, fun c _ m g v _ => Off.rule (r := stR[0]) (st_mem (by simp [stR])) rfl (vl [tls v]) rfl trivial⟩
  | equal a b =>
    intro ρ t
    rcases a with i | c <;> [skip; exact c.elim]
    rcases b with j | c <;> [skip; exact c.elim]
    refine ⟨0, fun c _ m g v h => ?_⟩
    have e : ρ i = ρ j := t
    have h1 := off_tls (S := stR) (A := nfAx) v (g i); have h2 := off_tls (S := stR) (A := nfAx) v (g j)
    rw [(h i).2] at h1; rw [(h j).2, ← e] at h2
    exact Off.rule (r := stR[1]) (st_mem (by simp [stR])) rfl (vl [ix (g i), ix (g j), tls v, nm (ρ i + c).toNat]) rfl
      (And.intro h1 (And.intro h2 trivial))
  | mem a b =>
    intro ρ t
    rcases a with i | c <;> [skip; exact c.elim]
    rcases b with j | c <;> [skip; exact c.elim]
    refine ⟨0, fun c _ m g v h => ?_⟩
    have e : ρ j = ρ i + 1 := t
    have h1 := off_tls (S := stR) (A := nfAx) v (g i); have h2 := off_tls (S := stR) (A := nfAx) v (g j)
    rw [(h i).2] at h1
    rw [(h j).2, show (ρ j + c).toNat = (ρ i + c).toNat + 1 by have := (h i).1; omega] at h2
    exact Off.rule (r := stR[2]) (st_mem (by simp [stR])) rfl (vl [ix (g i), ix (g j), tls v, nm (ρ i + c).toNat]) rfl
      (And.intro h1 (And.intro h2 trivial))
  | imp p q ih ig =>
    intro ρ t
    obtain ⟨b1, h1⟩ := ih t.1; obtain ⟨b2, h2⟩ := ig t.2
    refine ⟨max b1 b2, fun c hc m g v h => ?_⟩
    exact Off.rule (r := stR[3]) (st_mem (by simp [stR])) rfl (vl [code (p.rename g), code (q.rename g), tls v]) rfl
      (And.intro (h1 c (le_trans (le_max_left _ _) hc) m g v h) (And.intro (h2 c (le_trans (le_max_right _ _) hc) m g v h) trivial))
  | @all n p ih =>
    intro ρ t
    obtain ⟨s, _, t⟩ := t
    obtain ⟨b, h1⟩ := ih t
    refine ⟨max b (-s), fun c hc m g v h => ?_⟩
    have hs : 0 ≤ s + c := by have := le_trans (le_max_right b (-s)) hc; omega
    have k := h1 c (le_trans (le_max_left _ _) hc) (m+1) (extend g) (Fin.snoc (α := fun _ => ℕ) v ((s + c).toNat + 1)) (by
      refine Fin.lastCases ?_ (fun i => ?_)
      · simp [hs]
      · simpa using h i)
    refine Off.rule (r := stR[4]) (st_mem (by simp [stR])) rfl (vl [code (p.rename (extend g)), tls v, nm (s + c).toNat]) rfl
      (And.intro ?_ trivial)
    have e : tls (Fin.snoc (α := fun _ => ℕ) v ((s + c).toNat + 1)) = pr (nm (s+c).toNat + 1) (tls v) := by
      simp only [tls, Fin.snoc_last, Fin.snoc_castSucc]; rfl
    rw [e] at k; exact k

/-- Every actual Comprehension axiom is an axiom in the sense of N. -/
theorem ax_code {n : ℕ} (φ : Fml Empty (n+1)) (h : ∃ ρ, StrictHomogeneity.Typed none φ ρ) :
    AxNF (Cmp (code (φ.rename (extend Fin.castSucc)))) := by
  obtain ⟨ρ, t⟩ := h
  obtain ⟨b, h⟩ := st_code φ t
  let c : ℤ := max b (Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ fun i => - ρ i)
  have hc : ∀ i, 0 ≤ ρ i + c := fun i => by
    have := (Finset.le_sup' (fun i => - ρ i) (Finset.mem_univ i)).trans (le_max_right b _)
    change - ρ i ≤ c at this; omega
  let v : Fin (n+2) → ℕ := Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ)
    (fun i => (ρ i.castSucc + c).toNat + 1) 0) ((ρ (Fin.last n) + c).toNat + 1)
  have k := h c (le_max_left _ _) (n+2) (extend Fin.castSucc) v (by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simp [v, hc]
    · simp [v, hc])
  refine axNF_iff.mpr (.inr ⟨_, nm (ρ (Fin.last n) + c).toNat, tls fun i => (ρ i.castSucc + c).toNat + 1, rfl, ?_⟩)
  have e : tls v = pr (nm (ρ (Fin.last n) + c).toNat + 1) (pr 0 (tls fun i => (ρ i.castSucc + c).toNat + 1)) := by
    simp only [tls, v, Fin.snoc_last, Fin.snoc_castSucc]; rfl
  rw [e] at k; exact k

theorem ext_eval {M : Type} {E : M → M → Prop} : extensionalitySentence.eval E Empty.elim Fin.elim0 ↔
    ∀ x y, (∀ z, E z x ↔ E z y) → x = y := by
  simp [extensionalitySentence, Fml.eval, Atom.eval, Fin.snoc]

/-- The comprehension axiom in a structure with a truth definition. -/
theorem Truth.cmp {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth Fml0 k0 E D) {b w : N}
    (f : Fml0 b) : D (Cmp b) w ↔ ∃ X : K, ∀ x : K, E x X ↔ D b (pr (cd x) (pr (cd X) w)) := by
  have f1 := fo_iff (fo_at 0 (nm 1)) f
  refine (t.exi cFo (fo_ex (fo_all f1))).trans (exists_congr fun X => ?_)
  refine (t.all _ _ (fo_all f1)).trans (forall_congr' fun x => ?_)
  rw [t.iff cFo f1, t.mem _ _ _ (fo_at _ _), nm1, va_z, va_1, va_z]

/-- A model of NF in the sense of N is a model of NF. -/
theorem nf_model {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth Fml0 k0 E D)
    (h : ∀ a, AxNF a → ∀ w, D a w) : CoherentTagged.NFModel E := by
  refine ⟨⟨k0⟩, ext_eval.mp ((t.sen cFo _ (fo_code _) 0).mp (h _ (axNF_iff.mpr (.inl rfl)) 0)), ?_⟩
  intro n φ hs w
  have k := (t.cmp (fo_code _)).mp (h _ (ax_code φ hs) (lst w))
  obtain ⟨X, hX⟩ := k
  refine ⟨X, fun x => (hX x).trans ?_⟩
  have := t.std cFo (φ.rename (extend Fin.castSucc)) (fo_code _) (pr (cd x) (pr (cd X) (lst w)))
    (Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) w X) x) (by
      refine Fin.lastCases ?_ (fun i => ?_)
      · rw [ix_last, va_z, Fin.snoc_last]
      · rw [ix_cast, va_S, Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [ix_last, va_z, Fin.snoc_last]
        · rw [ix_cast, va_S, Fin.snoc_castSucc]; exact va_lst w i)
  refine this.trans ((Fml.eval_rename ..).trans (iff_of_eq (congrArg _ ?_)))
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp
end PAProof
