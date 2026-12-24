import BoffaF.CompilerBase
import Consistency

/-!
# Connecting the finite basis to the original NF axiom scheme

The target is the very same WeakBoffa.NFTheory used by
MacLane.conNF_of_conBoffaMacLane. The quantifier case allocates a fresh
typed slot, so disjoint branches do not have to agree on binder types.
-/

namespace BoffaF
open StrictHomogeneity StrictHomogeneity.CoherentTagged StrictHomogeneity.WeakBoffa
open FirstOrder Language

namespace NF
open DirectCompiler
variable (M : NF)

theorem compileTyped {l : ℕ} (φ : Fml Empty l) {τ : Fin l → ℤ} (h : Typed none φ τ) :
    ∃ c : ℤ, ∀ d : ℤ, c ≤ d → ∀ s : Fin l → ℕ,
      (∀ i, (level (s i) : ℤ) = τ i + d) →
      M.Definable (fun ρ => φ.eval M.N.mem Empty.elim (fun i => ρ (s i))) := by
  induction φ with
  | bot =>
      refine ⟨0, fun _ _ _ _ => ?_⟩
      exact (Definable.eq (M := M) (i := 0) (j := 0) rfl).neg.changePred
        (fun ρ => by simp [Fml.eval])
  | equal a b =>
      refine ⟨0, fun d _ s hs => ?_⟩
      cases a with
      | constant z => exact z.elim
      | var i =>
          cases b with
          | constant z => exact z.elim
          | var j =>
              change τ i = τ j at h
              have hi := hs i
              have hj := hs j
              exact Definable.eq (M := M) (i := s i) (j := s j) (by omega)
  | mem a b =>
      refine ⟨0, fun d _ s hs => ?_⟩
      cases a with
      | constant z => exact z.elim
      | var i =>
          cases b with
          | constant z => exact z.elim
          | var j =>
              change τ j = τ i + 1 at h
              have hi := hs i
              have hj := hs j
              exact Definable.mem (M := M) (i := s i) (j := s j) (by omega)
  | imp p q ih ig =>
      obtain ⟨a,ha⟩ := ih h.1
      obtain ⟨b,hb⟩ := ig h.2
      exact ⟨max a b,fun d hd s hs =>
        (ha d (by omega) s hs).imp (hb d (by omega) s hs)⟩
  | @all l p ih =>
      obtain ⟨t,_,hp⟩ := h
      obtain ⟨a,ha⟩ := ih hp
      refine ⟨max a (-t), ?_⟩
      intro d hd s hs
      obtain ⟨j,hj,gt⟩ := fresh (t+d).toNat (Finset.univ.sup s)
      have hne (i : Fin l) : s i ≠ j :=
        (lt_of_le_of_lt (Finset.le_sup (f := s) (Finset.mem_univ i)) gt).ne
      have H := ha d (by omega) (Fin.snoc s j) (by
        intro i
        refine Fin.lastCases ?_ (fun u => ?_) i
        · simp only [Fin.snoc_last]
          omega
        · simpa only [Fin.snoc_castSucc] using hs u)
      apply (Definable.all j H).changePred
      intro ρ
      apply forall_congr'
      intro x
      have e : (fun i => Update ρ j x (Fin.snoc (α := fun _ => ℕ) s j i)) =
          Fin.snoc (fun i => ρ (s i)) x := by
        funext i
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simp
        · simp [update_ne _ _ (hne k)]
      rw [e]

theorem full : NFModel M.N.mem := by
  refine ⟨⟨M.N.interRel⟩, M.ext, ?_⟩
  rintro l φ ⟨τ,h⟩ w
  obtain ⟨c,H⟩ := M.compileTyped φ h
  let b := Finset.univ.sup (fun i => (-τ i).toNat)
  let d := max c (b : ℤ)
  let s (i : Fin (l+1)) := Nat.pair (τ i + d).toNat i.val
  have hs (i : Fin (l+1)) : (level (s i) : ℤ) = τ i + d := by
    have hle : (-τ i).toNat ≤ b :=
      Finset.le_sup (f := fun i => (-τ i).toNat) (Finset.mem_univ i)
    simp only [s, level_pair]
    dsimp [d]
    omega
  let ρ : ℕ → M.A := fun k =>
    if e : (Nat.unpair k).2 < l then w ⟨(Nat.unpair k).2,e⟩ else M.N.interRel
  let j := s (Fin.last l)
  obtain ⟨X,hX⟩ := (H d (le_max_left _ _) s hs).collect ρ j
  refine ⟨X,fun x => ?_⟩
  have e : (fun i => Update ρ j x (s i)) = Fin.snoc w x := by
    funext i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simp only [j, update_same, Fin.snoc_last]
    · have neq : s u.castSucc ≠ j := by
        intro eq
        have hh := congrArg (fun k => (Nat.unpair k).2) eq
        simp only [s, j, Nat.unpair_pair, Fin.val_castSucc, Fin.val_last] at hh
        exact u.isLt.ne hh
      rw [update_ne _ _ neq, Fin.snoc_castSucc]
      simp [ρ, s, Nat.unpair_pair, u.isLt]
  have hx := hX x
  rw [e] at hx
  exact hx

end NF

/-- Soundness alone suffices in this direction. -/
theorem basis_to_consistency (h : HasNF) : Ground.Consistent WeakBoffa.NFTheory := by
  obtain ⟨A,N,he⟩ := h
  let M : NF := ⟨A,N,he⟩
  exact Ground.soundness (WeakBoffa.nf_satisfiable M.full)

end BoffaF
