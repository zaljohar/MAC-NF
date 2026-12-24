import PAProof
set_option linter.concreteInstances false
/-! Semantic checks D1-D7 for the theorem "PA proves Con(Mac) <-> Con(NF)". -/
open FirstOrder Language PAProof
open BoffaF.Obstruction BoffaF.Obstruction.PA
open StrictHomogeneity (Fml Typed)
open StrictHomogeneity.BoundedBoffa (Delta0)
namespace AuditPA

/-! ## D1. The language and the axioms are those of ordinary PA -/
theorem d1_symbols : (∀ n, IsEmpty (lang.Relations n)) ∧
    ∀ n (f : lang.Functions n), (⟨n, f⟩ : Σ n, lang.Functions n) ∈
      [(⟨0, Fn.zero⟩ : Σ n, lang.Functions n), ⟨1, Fn.succ⟩, ⟨2, Fn.plus⟩, ⟨2, Fn.times⟩] :=
  ⟨fun _ => ⟨fun r => nomatch r⟩, fun _ f => by cases f <;> simp⟩

section
variable (M : Type) [lang.Structure M]
abbrev o : M := Structure.funMap (L := lang) Fn.zero Fin.elim0
variable {M}
abbrev su (x : M) : M := Structure.funMap (L := lang) Fn.succ ![x]
abbrev ad (x y : M) : M := Structure.funMap (L := lang) Fn.plus ![x, y]
abbrev mu (x y : M) : M := Structure.funMap (L := lang) Fn.times ![x, y]
variable {α : Type} (v : α → M)
theorem rz : (z : lang.Term α).realize v = o M := by
  simp only [z, Term.realize]; exact congrArg _ (Subsingleton.elim _ _)
theorem rs (a : lang.Term α) : (s a).realize v = su (a.realize v) := by
  simp only [s, Term.realize]; refine congrArg _ (funext fun i => ?_); fin_cases i; rfl
theorem rp (a b : lang.Term α) : (plus a b).realize v = ad (a.realize v) (b.realize v) := by
  simp only [plus, Term.realize]; refine congrArg _ (funext fun i => ?_); fin_cases i <;> rfl
theorem rt (a b : lang.Term α) : (times a b).realize v = mu (a.realize v) (b.realize v) := by
  simp only [times, Term.realize]; refine congrArg _ (funext fun i => ?_); fin_cases i <;> rfl
theorem cl {n} (φ : lang.Formula (Fin n)) : M ⊨ close φ ↔ ∀ v : Fin n → M, φ.Realize v := by
  unfold close Sentence.Realize
  rw [BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr φ
theorem bind {n} (φ : Family n) (v : Fin n → M) (w : Fin 1 → M) :
    (bindLast φ).Realize v w ↔ φ.Realize (Sum.elim v w) := by
  unfold bindLast
  rw [BoundedFormula.realize_relabel, Formula.Realize, Function.comp_id,
    Fin.castAdd_zero, Fin.cast_refl, Function.comp_id,
    Subsingleton.elim (w ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) default]
theorem at0 {n} (φ : Family n) (v : Fin n → M) :
    (atZero φ).Realize v ↔ φ.Realize (Sum.elim v ![o M]) := by
  unfold atZero Formula.Realize
  rw [BoundedFormula.realize_subst]
  refine iff_of_eq (congrArg (fun f => BoundedFormula.Realize φ f _) (funext fun a => ?_))
  rcases a with i | i
  · rfl
  · fin_cases i; exact rz v
theorem atS {n} (φ : Family n) (v : Fin n → M) (x : M) :
    (atSucc φ).Realize (Sum.elim v ![x]) ↔ φ.Realize (Sum.elim v ![su x]) := by
  unfold atSucc Formula.Realize
  rw [BoundedFormula.realize_subst]
  refine iff_of_eq (congrArg (fun f => BoundedFormula.Realize φ f _) (funext fun a => ?_))
  rcases a with i | i
  · rfl
  · fin_cases i; exact rs _ _
theorem ind_iff {n} (φ : Family n) : M ⊨ inductionSentence φ ↔ ∀ v : Fin n → M,
    φ.Realize (Sum.elim v ![o M]) →
    (∀ x, φ.Realize (Sum.elim v ![x]) → φ.Realize (Sum.elim v ![su x])) →
    ∀ x, φ.Realize (Sum.elim v ![x]) := by
  have h1 : ∀ w : Fin 1 → M, w = ![w 0] := fun w => by funext i; fin_cases i; rfl
  unfold inductionSentence
  rw [cl]
  refine forall_congr' fun v => ?_
  rw [Formula.realize_imp, Formula.realize_imp, at0]
  refine imp_congr Iff.rfl (imp_congr ?_ ?_)
  · rw [BoundedFormula.realize_alls]
    constructor
    · intro h x hx
      have := BoundedFormula.realize_imp.mp (h ![x]) ((bind _ _ _).mpr hx)
      exact (atS _ _ _).mp ((bind _ _ _).mp this)
    · intro h w
      rw [h1 w]
      exact BoundedFormula.realize_imp.mpr fun k =>
        (bind _ _ _).mpr ((atS _ _ _).mpr (h _ ((bind _ _ _).mp k)))
  · rw [BoundedFormula.realize_alls]
    exact ⟨fun h x => (bind _ _ _).mp (h ![x]), fun h w => by
      rw [h1 w]; exact (bind _ _ _).mpr (h _)⟩
end

/-- A structure satisfies `theory` exactly when the six usual axioms for 0, successor, + and ·
hold, with induction for every formula with parameters. Nothing more is assumed. -/
theorem d1_pa (M : Type) [lang.Structure M] : M ⊨ theory ↔
    (∀ x : M, su x ≠ o M) ∧ (∀ x y : M, su x = su y → x = y) ∧
    (∀ x : M, ad x (o M) = x) ∧ (∀ x y : M, ad x (su y) = su (ad x y)) ∧
    (∀ x : M, mu x (o M) = o M) ∧ (∀ x y : M, mu x (su y) = ad (mu x y) x) ∧
    ∀ n (φ : lang.Formula (Fin n ⊕ Fin 1)) (v : Fin n → M),
      φ.Realize (Sum.elim v ![o M]) →
      (∀ x, φ.Realize (Sum.elim v ![x]) → φ.Realize (Sum.elim v ![su x])) →
      ∀ x, φ.Realize (Sum.elim v ![x]) := by
  have e : M ⊨ theory ↔ (M ⊨ noZero ∧ M ⊨ injective ∧ M ⊨ plusZero ∧ M ⊨ plusSucc ∧
      M ⊨ timesZero ∧ M ⊨ timesSucc ∧ ∀ n (φ : Family n), M ⊨ inductionSentence φ) := by
    rw [Theory.model_iff]
    exact ⟨fun h => ⟨h _ .nz, h _ .inj, h _ .add0, h _ .addS, h _ .mul0, h _ .mulS, fun _ φ => h _ (.ind φ)⟩,
      fun ⟨a, b, c, d, e, f, g⟩ σ h => by cases h; exacts [a, b, c, d, e, f, g _ _]⟩
  rw [e]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_
    (forall_congr' fun n => forall_congr' fun φ => ind_iff φ))))))
  · unfold noZero; rw [cl]; simp only [Formula.realize_not, Formula.realize_equal, rs, rz, Term.realize_var]
    exact ⟨fun h x => h ![x], fun h v => h _⟩
  · unfold injective; rw [cl]; simp only [Formula.realize_imp, Formula.realize_equal, rs, Term.realize_var]
    exact ⟨fun h x y => h ![x, y], fun h v => h _ _⟩
  · unfold plusZero; rw [cl]; simp only [Formula.realize_equal, rp, rz, Term.realize_var]
    exact ⟨fun h x => h ![x], fun h v => h _⟩
  · unfold plusSucc; rw [cl]; simp only [Formula.realize_equal, rp, rs, Term.realize_var]
    exact ⟨fun h x y => h ![x, y], fun h v => h _ _⟩
  · unfold timesZero; rw [cl]; simp only [Formula.realize_equal, rt, rz, Term.realize_var]
    exact ⟨fun h x => h ![x], fun h v => h _⟩
  · unfold timesSucc; rw [cl]; simp only [Formula.realize_equal, rt, rp, rs, Term.realize_var]
    exact ⟨fun h x y => h ![x, y], fun h v => h _ _⟩

/-- The ordinary numbers, with the ordinary operations, are a model. -/
theorem d1_standard : (ℕ ⊨ theory) ∧ o ℕ = 0 ∧ (∀ x : ℕ, su x = x + 1) ∧
    (∀ x y : ℕ, ad x y = x + y) ∧ ∀ x y : ℕ, mu x y = x * y :=
  ⟨model_std, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-! ## D2. What the two sentences say, in every model of PA -/
/-- The two lists of rules differ only in the auxiliary rules and the axioms. -/
theorem d2_rules : macR = core ++ (fmR ++ (dlR ++ macAx)) ∧ nfR = core ++ (fmR ++ (stR ++ nfAx)) ∧
    conMac = never macR (Ex.ref Ex.nil) ∧ conNF = never nfR (Ex.ref Ex.nil) := ⟨rfl, rfl, rfl, rfl⟩
section
variable [G : Gnd]
/-- Con(Mac): no coded finite sequence ends in the closed empty branch, each line following
by a rule from earlier lines. -/
theorem d2_mac : (N ⊨ conMac) ↔ ¬ ∃ s n : N, PAProof.get s n = tg 2 0 ∧
    ∀ i ≤ n, Fire (fun _ => False) macR (fun y => ∃ j < i, PAProof.get s j = y) (PAProof.get s i) :=
  r_never macR_ok _ rfl
theorem d2_nf : (N ⊨ conNF) ↔ ¬ ∃ s n : N, PAProof.get s n = tg 2 0 ∧
    ∀ i ≤ n, Fire (fun _ => False) nfR (fun y => ∃ j < i, PAProof.get s j = y) (PAProof.get s i) :=
  r_never nfR_ok _ rfl
/-- What it means that a line follows by a rule. -/
theorem d2_step (R : List Rl) (P : N → Prop) (x : N) : Fire (fun _ => False) R P x ↔
    ∃ r ∈ R, ∃ w : ℕ → N, x = r.head.val w ∧ (∀ p ∈ r.prem, P (p.val w)) ∧
      ∀ g ∈ r.less, g.1.val w < g.2.val w := by
  constructor
  · rintro (h | ⟨r, hr, w, e, hp, hg⟩)
    · exact h.elim
    · exact ⟨r, hr, w, e.symm, hp, hg⟩
  · rintro ⟨r, hr, w, e, hp, hg⟩; exact .inr ⟨r, hr, w, e.symm, hp, hg⟩
/-- A model of the coded axioms is a model of the actual theory. -/
theorem d2_mac_model {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop}
    (t : Truth Fml0 k0 E D) (h : ∀ a, AxMac a → ∀ w, D a w) :
    StrictHomogeneity.MacLane.BaseProperties E := mac_model t h
theorem d2_nf_model {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop}
    (t : Truth Fml0 k0 E D) (h : ∀ a, AxNF a → ∀ w, D a w) :
    StrictHomogeneity.CoherentTagged.NFModel E := nf_model t h

/-! ## D3. The full axiom schemes, with parameters, in every model of PA -/
theorem d3_nf {n : ℕ} (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ) :
    AxNF (Cmp (PAProof.code (φ.rename (StrictHomogeneity.extend Fin.castSucc)))) := ax_code φ h
theorem d3_mac {n : ℕ} {φ : Fml Empty n} (h : Delta0 φ) (m : ℕ) (g : Fin n → Fin m) (v : Fin m → ℕ)
    (hv : ∀ i, v (g i) = 1) : Dl (PAProof.code (φ.rename g)) (tls v) := dl_code h m g v hv
theorem d3_nf_only {a : N} (h : AxNF a) : a = PAProof.code StrictHomogeneity.extensionalitySentence ∨
    ∃ b s t, a = Cmp b ∧ St b (pr (s + 1) (pr 0 t)) := axNF_iff.mp h
theorem d3_mac_only {a : N} (h : AxMac a) : (∃ σ ∈ macL, a = PAProof.code σ) ∨
    ∃ b t, a = Spn b ∧ Dl b (pr 1 (pr 0 t)) := axMac_iff.mp h
end

/-! ## D4. No hidden hypothesis: every model of PA, stated without the working class `Gnd` -/
theorem d4_every_model (M : Type) [i : lang.Structure M] [ne : Nonempty M] (h : M ⊨ theory) :
    (M ⊨ conMac) ↔ (M ⊨ conNF) := by
  let g : Gnd := ⟨M, i, ne, h, False, fun h => h.elim⟩
  exact (conMac_iff' (G := g)).trans ((mac_iff_nf (G := g)).trans (conNF_iff' (G := g)).symm)

/-! ## D5. In a general model induction is used only for formulas -/
section
variable [G : Gnd]
/-- Outside the ordinary numbers, a usable property is one given by a formula with parameters. -/
theorem d5_formula (hf : ¬ G.full) (P : (ℕ → N) → Prop) :
    D P ↔ ∃ φ : lang.Formula (N ⊕ ℕ), ∀ v, φ.Realize (Sum.elim id v) ↔ P v := by
  unfold D; exact or_iff_right hf
theorem d5_ind {P : N → Prop} (d : Dp P) (h0 : P 0) (hs : ∀ n, P n → P (n + 1)) (n : N) : P n :=
  PAProof.ind d h0 hs n
end

/-! ## D6. No other principle is used: see `AxiomScan.lean`, which covers every declaration. -/

/-! ## D7. "PA proves" is an actual finite derivation -/
theorem d7_expanded : Tableau.Refute (Ground.Bad (theory ∪ {(conMac.iff conNF).not}))
    Ground.supp Ground.inst [] := pa_proves
/-- Provable means true in every model of PA. -/
theorem d7_models (σ : lang.Sentence) : Provable σ ↔
    ∀ (M : Type) [lang.Structure M] [Nonempty M], M ⊨ theory → M ⊨ σ := by
  constructor
  · intro h M _ _ hM
    by_contra c
    haveI : M ⊨ theory ∪ {σ.not} := Theory.model_union_iff.mpr ⟨hM,
      Theory.model_singleton_iff.mpr ((Sentence.realize_not _).mpr c)⟩
    exact Ground.soundness (Theory.Model.isSatisfiable M) h
  · intro h
    exact provable_of_true fun {G} => h G.N G.h
/-- Finitely many axioms are used. -/
theorem d7_finite : ∃ s : Finset lang.Sentence, (s : lang.Theory) ⊆ theory ∪ {(conMac.iff conNF).not} ∧
    Ground.Derivation (s : lang.Theory) [] := by
  obtain ⟨s, h, k⟩ := Ground.finite_support pa_proves
  exact ⟨s, h, k _ (Set.Subset.refl _)⟩
theorem d7_true : ℕ ⊨ conMac.iff conNF := standard_sound _ pa_proves
/-- The older theorem follows from the PA theorem. -/
theorem d7_recovers : Ground.Consistent ExactMac.Mac ↔
    Ground.Consistent StrictHomogeneity.WeakBoffa.NFTheory := by
  have h := d7_true
  rwa [Sentence.realize_iff, conMac_true, conNF_true] at h

#print axioms d1_symbols
#print axioms d1_pa
#print axioms d1_standard
#print axioms d2_mac
#print axioms d2_nf
#print axioms d3_nf
#print axioms d3_mac
#print axioms d4_every_model
#print axioms d5_formula
#print axioms d7_expanded
#print axioms d7_models
#print axioms d7_finite
#print axioms d7_recovers
end AuditPA
