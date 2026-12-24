import ZFF.Axioms

/-!
# Classical first-order natural deduction with equality

The object-language terms and formulas are ordinary finite syntax.
Opening a quantifier adds one fresh index, so all formulas already
in the context are weakened in the eigenvariable rules. The bottom
formula has neither variables nor parameters.

The predicate `ZFF.Con` below is syntactic. It mentions no model,
semantic validity, soundness hypothesis, or graph construction.
-/

namespace ZFF
namespace FOL
universe u

inductive Derives : List Formula → Formula → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives Γ p
  | ax {Γ p} : Axiom p → Derives Γ p
  | weaken {Γ Δ p} : (∀ q, q ∈ Γ → q ∈ Δ) → Derives Γ p → Derives Δ p
  | sub {Γ p} (σ : Nat → T) : Derives Γ p →
      Derives (Γ.map (Formula.sub σ)) (p.sub σ)
  | botE {Γ p} : Derives Γ .bot → Derives Γ p
  | dne {Γ p} : Derives Γ (.imp (.imp p .bot) .bot) → Derives Γ p
  | impI {Γ p q} : Derives (p :: Γ) q → Derives Γ (.imp p q)
  | impE {Γ p q} : Derives Γ (.imp p q) → Derives Γ p → Derives Γ q
  | andI {Γ p q} : Derives Γ p → Derives Γ q → Derives Γ (.conj p q)
  | andL {Γ p q} : Derives Γ (.conj p q) → Derives Γ p
  | andR {Γ p q} : Derives Γ (.conj p q) → Derives Γ q
  | orL {Γ p q} : Derives Γ p → Derives Γ (.disj p q)
  | orR {Γ p q} : Derives Γ q → Derives Γ (.disj p q)
  | orE {Γ p q r} : Derives Γ (.disj p q) → Derives (p :: Γ) r →
      Derives (q :: Γ) r → Derives Γ r
  | biI {Γ p q} : Derives Γ (.imp p q) → Derives Γ (.imp q p) → Derives Γ (.bi p q)
  | biL {Γ p q} : Derives Γ (.bi p q) → Derives Γ (.imp p q)
  | biR {Γ p q} : Derives Γ (.bi p q) → Derives Γ (.imp q p)
  | allI {Γ : List Formula} {p} :
      Derives (Γ.map Formula.weaken) p → Derives Γ (.all p)
  | allE {Γ p} (t : T) : Derives Γ (.all p) → Derives Γ (p.inst t)
  | exI {Γ} (p : Formula) (t : T) : Derives Γ (p.inst t) → Derives Γ (.ex p)
  | exE {Γ p} {q : Formula} : Derives Γ (.ex p) →
      Derives (p :: Γ.map Formula.weaken) q.weaken → Derives Γ q
  | refl {Γ} (t : T) : Derives Γ (.eq t t)
  | subst {Γ src t} (p : Formula) : Derives Γ (.eq src t) → Derives Γ (p.inst src) →
      Derives Γ (p.inst t)

variable {M : Type u} {w : World M} {ρ : Nat → M} {Γ : List Formula}

def Holds (w : World M) (ρ : Nat → M) (Γ : List Formula) : Prop :=
  ∀ p, p ∈ Γ → p.trueAt w ρ

theorem Holds.cons {p : Formula} (h : Holds w ρ Γ) (hp : p.trueAt w ρ) :
    Holds w ρ (p :: Γ) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact hp
  · exact h q hq

theorem Holds.weaken (h : Holds w ρ Γ) (x : M) :
    Holds w (push x ρ) (Γ.map Formula.weaken) := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact (q.weaken_true w ρ x).mpr (h q hq)

theorem Holds.reval {σ : Nat → T} (h : Holds w ρ (Γ.map (Formula.sub σ))) :
    Holds w (FOL.reval w ρ σ) Γ := by
  intro p hp
  exact (p.sub_true w ρ σ).mp (h _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

theorem Derives.sound (model : Models w.B w.S w.F) {p : Formula} (d : Derives Γ p)
    (ρ : Nat → M) (valid : Holds w ρ Γ) : p.trueAt w ρ := by
  induction d generalizing ρ with
  | hyp h => exact valid _ h
  | ax h => exact h.sound w model ρ
  | weaken subctx _ ih => exact ih ρ (fun q hq => valid q (subctx q hq))
  | sub σ _ ih => exact (Formula.sub_true w _ ρ σ).mpr (ih _ valid.reval)
  | botE _ ih => exact False.elim (ih ρ valid)
  | dne _ ih => exact Classical.byContradiction (ih ρ valid)
  | impI _ ih => exact fun hp => ih ρ (valid.cons hp)
  | impE _ _ i j => exact i ρ valid (j ρ valid)
  | andI _ _ i j => exact ⟨i ρ valid, j ρ valid⟩
  | andL _ ih => exact (ih ρ valid).1
  | andR _ ih => exact (ih ρ valid).2
  | orL _ ih => exact Or.inl (ih ρ valid)
  | orR _ ih => exact Or.inr (ih ρ valid)
  | orE _ _ _ i j k =>
      rcases i ρ valid with hp | hq
      · exact j ρ (valid.cons hp)
      · exact k ρ (valid.cons hq)
  | biI _ _ i j => exact ⟨i ρ valid, j ρ valid⟩
  | biL _ ih => exact (ih ρ valid).mp
  | biR _ ih => exact (ih ρ valid).mpr
  | allI _ ih => exact fun x => ih _ (valid.weaken x)
  | allE t _ ih => exact (Formula.inst_true w _ ρ t).mpr (ih ρ valid (t.val w ρ))
  | exI p t _ ih => exact ⟨t.val w ρ, (p.inst_true w ρ t).mp (ih ρ valid)⟩
  | exE _ _ i j =>
      obtain ⟨x, hx⟩ := i ρ valid
      exact (Formula.weaken_true w _ ρ x).mp (j _ ((valid.weaken x).cons hx))
  | refl _ => rfl
  | @subst _ src t p _ _ i j =>
      have he : src.val w ρ = t.val w ρ := i ρ valid
      apply (p.inst_true w ρ t).mpr
      rw [← he]
      exact (p.inst_true w ρ src).mp (j ρ valid)

end FOL

/-- No closed proof of falsity in the specified first-order calculus. -/
def Con : Prop := ¬ FOL.Derives [] .bot

universe u

theorem con_of_model : HasModel.{u} → Con := by
  rintro ⟨M, B, S, F, h⟩ d
  exact d.sound (w := ⟨B, S, F⟩) h (fun _ => S)
    (fun _ hm => False.elim (List.not_mem_nil hm))

end ZFF
