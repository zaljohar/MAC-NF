import PAProof.Standard

/-! # Induction on stratified and on bounded formulas -/

namespace PAProof
open Ex StrictHomogeneity StrictHomogeneity.BoundedBoffa StrictHomogeneity.MacLane DefinableMaps
variable [G : Gnd]
deriving instance DecidableEq for Rl

/-- φ is stratified with the types τ. -/
def St (a t : N) : Prop := Off nfR (tg 4 (pr a t))
/-- φ is bounded, with usable variables marked 1 in τ. -/
def Dl (a t : N) : Prop := Off macR (tg 5 (pr a t))

theorem off_at {S A : List Rl} (g : Good S A) {e i c : N} (h : Off (Th S A) (tg 0 (pr e (pr i c)))) :
    look e i = c := by
  refine Der.ind (P := fun x => ∀ e i c, x = tg 0 (pr e (pr i c)) → look e i = c) (by pdf) ?_ h e i c rfl
  rintro x (h | ⟨r, hr, w, e, hp, _⟩) e' i c rfl
  · exact h.elim
  rw [Ex.tag_val (g.no99 hr)] at e
  obtain ⟨e1, e2⟩ := tg_inj.mp e
  have hc := g.tag2 hr (by omega)
  have key : ∀ r ∈ core, r.head.tag = 0 → r = core[0] ∨ r = core[1] ∨ r = core[2] := by decide
  rcases key r hc e1 with rfl | rfl | rfl
  · obtain ⟨rfl, k⟩ := pr_inj (show pr 0 (pr (w 0) 0) = pr e' (pr i c) from e2)
    obtain ⟨rfl, rfl⟩ := pr_inj k; exact look_nil _
  · obtain ⟨rfl, k⟩ := pr_inj (show pr (pr (w 0) (w 1)) (pr 0 (w 0)) = pr e' (pr i c) from e2)
    obtain ⟨rfl, rfl⟩ := pr_inj k; exact look_z _ _
  · obtain ⟨rfl, k⟩ := pr_inj (show pr (pr (w 0) (w 1)) (pr (w 2 + 1) (w 3)) = pr e' (pr i c) from e2)
    obtain ⟨rfl, rfl⟩ := pr_inj k
    rw [look_S]; exact hp _ (List.mem_singleton.mpr rfl) _ _ _ rfl

/-- Induction on stratified formulas. -/
theorem St.ind {P : N → N → Prop} (dP : Dp fun p : N × N => P p.1 p.2)
    (bot : ∀ t, P Bot t)
    (eq : ∀ i j t s, look t i = s + 1 → look t j = s + 1 → P (At 1 i j) t)
    (mem : ∀ i j t s, look t i = s + 1 → look t j = s + 1 + 1 → P (At 2 i j) t)
    (imp : ∀ a b t, P a t → P b t → P (Imp a b) t)
    (all : ∀ a t s, P a (pr (s + 1) t) → P (All a) t) {a t : N} (h : St a t) : P a t := by
  have dO := dOff nfGood.ok
  let Q : N → Prop := fun x => Off nfR x ∧ ∀ a t, x = tg 4 (pr a t) → P a t
  refine (Der.ind (P := Q) (by dsimp only [Q, nfR]; pdf) ?_ h).2 a t rfl
  rintro x (h | ⟨r, hr, w, e, hp, hg⟩)
  · exact h.elim
  refine ⟨Der.mk (.inr ⟨r, hr, w, e, fun p k => (hp p k).1, hg⟩), ?_⟩
  rintro a t rfl
  rw [Ex.tag_val (nfGood.no99 hr)] at e
  obtain ⟨e1, e2⟩ := tg_inj.mp e
  have hs := nfGood.tag45 hr (.inl e1)
  have hp := AllL.of hp
  have at' : ∀ {e i c}, Off nfR (tg 0 (pr e (pr i c))) → look e i = c := off_at nfGood
  simp only [stR, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr Bot (w 0) = pr a t from e2); exact bot _
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (At 1 (w 0) (w 1)) (w 2) = pr a t from e2)
    exact eq _ _ _ (w 3) (at' hp.1.1) (at' hp.2.1.1)
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (At 2 (w 0) (w 1)) (w 2) = pr a t from e2)
    exact mem _ _ _ (w 3) (at' hp.1.1) (at' hp.2.1.1)
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (Imp (w 0) (w 1)) (w 2) = pr a t from e2)
    exact imp _ _ _ (hp.1.2 _ _ rfl) (hp.2.1.2 _ _ rfl)
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (All (w 0)) (w 1) = pr a t from e2)
    exact all _ _ (w 2) (hp.1.2 _ _ rfl)

/-- Induction on bounded formulas. -/
theorem Dl.ind {P : N → N → Prop} (dP : Dp fun p : N × N => P p.1 p.2)
    (bot : ∀ t, P Bot t)
    (eq : ∀ i j t, look t i = 1 → look t j = 1 → P (At 1 i j) t)
    (mem : ∀ i j t, look t i = 1 → look t j = 1 → P (At 2 i j) t)
    (imp : ∀ a b t, P a t → P b t → P (Imp a b) t)
    (all : ∀ i a t, look t i = 1 → P a (pr 1 t) → P (All (Imp (At 2 0 (i + 1)) a)) t) {a t : N} (h : Dl a t) :
    P a t := by
  have dO := dOff macGood.ok
  let Q : N → Prop := fun x => Off macR x ∧ ∀ a t, x = tg 5 (pr a t) → P a t
  refine (Der.ind (P := Q) (by dsimp only [Q, macR]; pdf) ?_ h).2 a t rfl
  rintro x (h | ⟨r, hr, w, e, hp, hg⟩)
  · exact h.elim
  refine ⟨Der.mk (.inr ⟨r, hr, w, e, fun p k => (hp p k).1, hg⟩), ?_⟩
  rintro a t rfl
  rw [Ex.tag_val (macGood.no99 hr)] at e
  obtain ⟨e1, e2⟩ := tg_inj.mp e
  have hs := macGood.tag45 hr (.inr e1)
  have hp := AllL.of hp
  have at' : ∀ {e i}, Off macR (tg 0 (pr e (pr i (nm 1)))) → look e i = 1 := fun h => (off_at macGood h).trans nm1
  simp only [dlR, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr Bot (w 0) = pr a t from e2); exact bot _
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (At 1 (w 0) (w 1)) (w 2) = pr a t from e2)
    exact eq _ _ _ (at' hp.1.1) (at' hp.2.1.1)
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (At 2 (w 0) (w 1)) (w 2) = pr a t from e2)
    exact mem _ _ _ (at' hp.1.1) (at' hp.2.1.1)
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (Imp (w 0) (w 1)) (w 2) = pr a t from e2)
    exact imp _ _ _ (hp.1.2 _ _ rfl) (hp.2.1.2 _ _ rfl)
  · obtain ⟨rfl, rfl⟩ := pr_inj (show pr (All (Imp (At 2 0 (w 0 + 1)) (w 1))) (w 2) = pr a t from e2)
    refine all _ _ _ (at' hp.1.1) (hp.2.1.2 _ _ ?_)
    rw [← nm1]; rfl

theorem dSt : Dp fun p : N × N => St p.1 p.2 := by
  have := dOff nfGood.ok; unfold St nfR; pdf
theorem dDl : Dp fun p : N × N => Dl p.1 p.2 := by
  have := dOff macGood.ok; unfold Dl macR; pdf
theorem St.fo {a t : N} (h : St a t) : Fml0 a := by
  have := dFo
  exact St.ind (P := fun a _ => Fml0 a) (by pdf) (fun _ => fo_bot) (fun _ _ _ _ _ _ => fo_eq _ _)
    (fun _ _ _ _ _ _ => fo_at _ _) (fun _ _ _ => fo_imp) (fun _ _ _ => fo_all) h
theorem Dl.fo {a t : N} (h : Dl a t) : Fml0 a := by
  have := dFo
  exact Dl.ind (P := fun a _ => Fml0 a) (by pdf) (fun _ => fo_bot) (fun _ _ _ _ _ => fo_eq _ _)
    (fun _ _ _ _ _ => fo_at _ _) (fun _ _ _ => fo_imp) (fun _ _ _ _ h => fo_all (fo_imp (fo_at _ _) h)) h

/-! ## Derived signs -/
def Neg (a : N) : N := Imp a Bot
def Conj (a b : N) : N := Neg (Imp a (Neg b))
def Iff' (a b : N) : N := Conj (Imp a b) (Imp b a)
def Exi (a : N) : N := Neg (All (Neg a))
theorem fo_neg {a : N} (h : Fml0 a) : Fml0 (Neg a) := fo_imp h fo_bot
theorem fo_conj {a b : N} (h : Fml0 a) (k : Fml0 b) : Fml0 (Conj a b) := fo_neg (fo_imp h (fo_neg k))
theorem fo_iff {a b : N} (h : Fml0 a) (k : Fml0 b) : Fml0 (Iff' a b) := fo_conj (fo_imp h k) (fo_imp k h)
theorem fo_ex {a : N} (h : Fml0 a) : Fml0 (Exi a) := fo_neg (fo_all (fo_neg h))
section
variable {F : N → Prop} {K : Type} [Cd K] {k0 : K} {E : K → K → Prop} {D : N → N → Prop} (h : Truth F k0 E D) (hF : Cls F)
include h hF
theorem Truth.neg {a w : N} (f : F (Neg a)) : D (Neg a) w ↔ ¬ D a w :=
  (h.imp _ _ _ f).trans (imp_congr Iff.rfl (iff_of_false (h.bot w) id))
theorem Truth.conj {a b w : N} (f : F (Conj a b)) : D (Conj a b) w ↔ D a w ∧ D b w := by
  have f1 := (hF.imp f).1
  unfold Conj at *
  rw [h.neg hF f, h.imp _ _ _ f1, h.neg hF (hF.imp f1).2]; tauto
theorem Truth.iff {a b w : N} (f : F (Iff' a b)) : D (Iff' a b) w ↔ (D a w ↔ D b w) := by
  have f1 := (hF.imp f).1
  have f2 := (hF.imp (hF.imp f1).2).1
  unfold Iff' at *
  rw [h.conj hF f, h.imp _ _ _ (hF.imp f1).1, h.imp _ _ _ f2]; tauto
theorem Truth.exi {a w : N} (f : F (Exi a)) : D (Exi a) w ↔ ∃ x : K, D a (pr (cd x) w) := by
  have f1 := (hF.imp f).1
  unfold Exi at *
  rw [h.neg hF f, h.all _ _ f1]
  simp only [h.neg hF (hF.all f1)]; push_neg; rfl
end

/-! ## The axioms -/
/-- The comprehension axiom for φ. -/
def Cmp (a : N) : N := Exi (All (Iff' (At 2 0 (nm 1)) a))
/-- The separation axiom for φ. -/
def Spn (a : N) : N := Exi (All (Iff' (At 2 0 (nm 1)) (Conj (At 2 0 (nm 2)) a)))
theorem axNF_iff {a : N} : AxNF a ↔ a = code extensionalitySentence ∨
    ∃ b s t, a = Cmp b ∧ St b (pr (s + 1) (pr 0 t)) := by
  constructor
  · intro h
    obtain ⟨r, hr, ht, w, e, hp⟩ := nfGood.inv h
    have hp := AllL.of hp
    have := nfGood.tag3 hr ht
    simp only [nfAx, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · refine .inl (e.symm.trans ?_)
      exact Ex.val_congr _ (by simp [axm, Ex.body, ofF_vars])
    · exact .inr ⟨w 0, w 1, w 2, e.symm, hp.1⟩
  · rintro (rfl | ⟨b, s, t, rfl, h⟩)
    · exact Off.rule (r := ⟨axm (ofF extensionalitySentence), [], []⟩) (by simp [Th, nfAx]) rfl (fun _ => 0) rfl trivial
    · exact Off.rule (r := ⟨axm (exi (all (iff (mem (.n 0) (.n 1)) (X 0)))), [st (X 0) (cons (.s (X 1)) (cons (.n 0) (X 2)))], []⟩)
        (by simp [Th, nfAx]) rfl (vl [b, s, t]) rfl (And.intro h trivial)
/-- The nine single axioms of Mac. -/
def macL : List (StrictHomogeneity.Fml Empty 0) := [extensionalitySentence, emptySentence, pairingSentence,
  CoherentTagged.unionSentence, powerSetSentence, ExactZF.infinitySentence, foundationSentence,
  transitiveContainmentSentence, rankSentence]
theorem axMac_iff {a : N} : AxMac a ↔ (∃ σ ∈ macL, a = code σ) ∨
    ∃ b t, a = Spn b ∧ Dl b (pr 1 (pr 0 t)) := by
  constructor
  · intro h
    obtain ⟨r, hr, ht, w, e, hp⟩ := macGood.inv h
    have hp := AllL.of hp
    have hx := macGood.tag3 hr ht
    have : (∃ σ ∈ macL, r = ⟨axm (ofF σ), [], []⟩) ∨ r = ⟨axm (exi (all (iff (mem (.n 0) (.n 1)) (conj (mem (.n 0) (.n 2)) (X 0))))),
        [dl (X 0) (cons one (cons (.n 0) (X 1)))], []⟩ := by
      simp only [macAx, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [macL, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      tauto
    rcases this with ⟨σ, hσ, rfl⟩ | rfl
    · refine .inl ⟨σ, hσ, e.symm.trans ?_⟩
      exact Ex.val_congr _ (by simp [axm, Ex.body, ofF_vars])
    · refine .inr ⟨w 0, w 1, e.symm, ?_⟩
      rw [← nm1]; exact hp.1
  · rintro (⟨σ, hσ, rfl⟩ | ⟨b, t, rfl, h⟩)
    · refine Off.rule (r := ⟨axm (ofF σ), [], []⟩) ?_ rfl (fun _ => 0) rfl trivial
      simp only [macL, List.mem_cons, List.not_mem_nil, or_false] at hσ
      rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Th, macAx]
    · refine Off.rule (r := ⟨axm (exi (all (iff (mem (.n 0) (.n 1)) (conj (mem (.n 0) (.n 2)) (X 0))))),
        [dl (X 0) (cons one (cons (.n 0) (X 1)))], []⟩) (by simp [Th, macAx]) rfl (vl [b, t]) rfl (And.intro ?_ trivial)
      rw [← nm1] at h; exact h
end PAProof
