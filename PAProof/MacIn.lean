import PAProof.NFIn
import ExactMac.Uniform.Check

/-!
# Bounded Separation for actual formulas

A model of Mac in the sense of N is a model of Mac.
-/

namespace PAProof
open StrictHomogeneity StrictHomogeneity.BoundedBoffa DefinableMaps CoherentTagged MacLane
variable [G : Gnd]

theorem dl_code {n : ℕ} {φ : Fml Empty n} (d : Delta0 φ) : ∀ (m : ℕ) (g : Fin n → Fin m) (v : Fin m → ℕ),
    (∀ i, v (g i) = 1) → Dl (code (φ.rename g)) (tls v) := by
  induction d with
  | bot => exact fun m g v _ => Off.rule (r := dlR[0]) (dl_mem (by simp [dlR])) rfl (vl [tls v]) rfl trivial
  | equal a b =>
    intro m g v h
    rcases a with i | c <;> [skip; exact c.elim]
    rcases b with j | c <;> [skip; exact c.elim]
    have h1 := off_tls (S := dlR) (A := macAx) v (g i); have h2 := off_tls (S := dlR) (A := macAx) v (g j)
    rw [h i] at h1; rw [h j] at h2
    exact Off.rule (r := dlR[1]) (dl_mem (by simp [dlR])) rfl (vl [ix (g i), ix (g j), tls v]) rfl
      (And.intro h1 (And.intro h2 trivial))
  | mem a b =>
    intro m g v h
    rcases a with i | c <;> [skip; exact c.elim]
    rcases b with j | c <;> [skip; exact c.elim]
    have h1 := off_tls (S := dlR) (A := macAx) v (g i); have h2 := off_tls (S := dlR) (A := macAx) v (g j)
    rw [h i] at h1; rw [h j] at h2
    exact Off.rule (r := dlR[2]) (dl_mem (by simp [dlR])) rfl (vl [ix (g i), ix (g j), tls v]) rfl
      (And.intro h1 (And.intro h2 trivial))
  | @imp n p q _ _ ih ig =>
    intro m g v h
    exact Off.rule (r := dlR[3]) (dl_mem (by simp [dlR])) rfl (vl [code (p.rename g), code (q.rename g), tls v]) rfl
      (And.intro (ih m g v h) (And.intro (ig m g v h) trivial))
  | @ball n a p _ ih =>
    intro m g v h
    rcases a with i | c <;> [skip; exact c.elim]
    have h1 := off_tls (S := dlR) (A := macAx) v (g i)
    rw [h i] at h1
    have k := ih (m+1) (extend g) (Fin.snoc (α := fun _ => ℕ) v 1) (by
      refine Fin.lastCases ?_ (fun i => ?_)
      · simp
      · simp [h i])
    have e : tls (Fin.snoc (α := fun _ => ℕ) v 1) = pr (nm 1) (tls v) := by
      simp only [tls, Fin.snoc_last, Fin.snoc_castSucc]
    rw [e] at k
    have q : code (Fml.rename (.all (.imp (.mem (.var (Fin.last n)) ((Atom.var i).rename Fin.castSucc)) p)) g) =
        All (Imp (At 2 0 (ix (g i) + 1)) (code (p.rename (extend g)))) := by
      change All (Imp (code (.mem (.var (extend g (Fin.last n))) (.var (extend g i.castSucc)))) _) = _
      rw [code_mem, extend_last, extend_castSucc]
      simp only [aix, ix_last, ix_cast]
      rfl
    rw [q]
    exact Off.rule (r := dlR[4]) (dl_mem (by simp [dlR])) rfl (vl [ix (g i), code (p.rename (extend g)), tls v]) rfl
      (And.intro h1 (And.intro k trivial))

/-- The separation axiom in a structure with a truth definition. -/
theorem Truth.spn {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth Fml0 k0 E D) {b w : N}
    (f : Fml0 b) : D (Spn b) w ↔ ∃ X : K, ∀ x : K, E x X ↔ E x (va k0 w 0) ∧ D b (pr (cd x) (pr (cd X) w)) := by
  have f0 := fo_conj (fo_at 0 (nm 2)) f
  have f1 := fo_iff (fo_at 0 (nm 1)) f0
  refine (t.exi cFo (fo_ex (fo_all f1))).trans (exists_congr fun X => ?_)
  refine (t.all _ _ (fo_all f1)).trans (forall_congr' fun x => ?_)
  rw [t.iff cFo f1, t.mem _ _ _ (fo_at _ _), t.conj cFo f0, t.mem _ _ _ (fo_at _ _),
    show nm (G := G) 2 = nm 1 + 1 from rfl, nm1, va_z, va_1, va_z, va_S, va_1]

theorem macL_props {K : Type} {E : K → K → Prop} (h : ∀ σ ∈ macL, σ.eval E Empty.elim Fin.elim0)
    (s : BoundedSeparation E) : BaseProperties E := by
  simp only [macL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨(eval_extensionality E).mp h1, (eval_emptySentence E).mp h2, eval_pairingSentence.mp h3,
    eval_unionSentence.mp h4, (eval_powerSetSentence E).mp h5, ExactZF.eval_infinitySentence.mp h6,
    eval_foundationSentence.mp h7, (eval_transitiveContainmentSentence E).mp h8, s, (eval_rankSentence E).mp h9⟩

/-- A model of Mac in the sense of N is a model of Mac. -/
theorem mac_model {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (t : Truth Fml0 k0 E D)
    (h : ∀ a, AxMac a → ∀ w, D a w) : BaseProperties E := by
  refine macL_props (fun σ hσ => (t.sen cFo σ (fo_code _) 0).mp (h _ (axMac_iff.mpr (.inl ⟨σ, hσ, rfl⟩)) 0)) ?_
  intro n φ d a v
  let g : Fin (n+1) → Fin (n+3) := extend fun i => i.castSucc.castSucc
  let m : Fin (n+3) → ℕ := Fin.snoc (α := fun _ => ℕ) (Fin.snoc (α := fun _ => ℕ) (fun _ => 1) 0) 1
  have k := dl_code d (n+3) g m (by
    refine Fin.lastCases ?_ (fun i => ?_)
    · simp [g, m]
    · simp [g, m])
  have e : tls m = pr 1 (pr 0 (tls fun _ : Fin (n+1) => 1)) := by
    simp only [tls, m, Fin.snoc_last, Fin.snoc_castSucc]; rw [nm1]; rfl
  rw [e] at k
  let v' : Fin (n+1) → K := Fin.snoc (α := fun _ => K) v a
  obtain ⟨X, hX⟩ := (t.spn (w := lst v') k.fo).mp (h _ (axMac_iff.mpr (.inr ⟨_, _, rfl, k⟩)) _)
  refine ⟨X, fun x => (hX x).trans ?_⟩
  have z : va k0 (lst v') 0 = a := by
    have := va_lst (k0 := k0) v' (Fin.last n); rw [ix_last] at this; rw [this]; simp [v']
  rw [z]
  refine and_congr Iff.rfl ?_
  have := t.std cFo (φ.rename g) (fo_code _) (pr (cd x) (pr (cd X) (lst v')))
    (Fin.snoc (α := fun _ => K) (Fin.snoc (α := fun _ => K) v' X) x) (by
      refine Fin.lastCases ?_ (fun i => ?_)
      · rw [ix_last, va_z, Fin.snoc_last]
      · rw [ix_cast, va_S, Fin.snoc_castSucc]
        refine Fin.lastCases ?_ (fun i => ?_) i
        · rw [ix_last, va_z, Fin.snoc_last]
        · rw [ix_cast, va_S, Fin.snoc_castSucc]; exact va_lst v' i)
  refine this.trans ((Fml.eval_rename ..).trans (iff_of_eq (congrArg _ ?_)))
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [g]
  · simp [g, v']
end PAProof
