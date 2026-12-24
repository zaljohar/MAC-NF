import BoffaF.Limit

/-!
Each level in the cumulative model is transitive. All free parameters of
a bounded formula can be put at one level. A bounded quantifier therefore
ranges over that same level, using the stratified predicate rel_mem.
-/

namespace BoffaF.NF
open StrictHomogeneity StrictHomogeneity.BoundedBoffa DirectCompiler
variable (M : NF)

theorem common {l : ℕ} (v : Fin l → M.Obj) :
    ∃ (n : ℕ) (w : Fin l → M.A), ∀ i, v i = M.emb n (w i) := by
  classical
  choose k x hx using fun i => M.covers (v i)
  let n := Finset.univ.sup k
  have hk (i : Fin l) : k i ≤ n := Finset.le_sup (f := k) (Finset.mem_univ i)
  exact ⟨n, fun i => M.push (k i) n (x i), fun i => (hx i).trans (M.emb_push (hk i) _).symm⟩

def values (n : ℕ) {l : ℕ} (s : Fin l → ℕ) (ρ : ℕ → M.A) : Fin l → M.Obj :=
  fun i => M.emb n (ρ (s i))

theorem new_value (n : ℕ) {l : ℕ} (s : Fin l → ℕ) (j : ℕ)
    (freshVar : ∀ i, s i ≠ j) (ρ : ℕ → M.A) (x : M.A) :
    M.values n (Fin.snoc s j) (Update ρ j x) =
      Fin.snoc (M.values n s ρ) (M.emb n x) := by
  funext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp [values]
  · simp [values, update_ne _ _ (freshVar k)]

theorem bounded_all (n : ℕ) (y : M.A) (P : M.Obj → Prop) :
    (∀ x, M.E (M.emb n x) (M.emb n y) → P (M.emb n x)) ↔
    (∀ a, M.E a (M.emb n y) → P a) := by
  constructor
  · intro h a ha
    obtain ⟨x,rfl⟩ := M.transitive_level n y a ha
    exact h x ha
  · exact fun h x => h (M.emb n x)

theorem translate (n : ℕ) {l : ℕ} {φ : Fml Empty l} (d : Delta0 φ) :
    ∀ s : Fin l → ℕ, (∀ i, level (s i) = n) →
      M.Definable (fun ρ => φ.eval M.E Empty.elim (M.values n s ρ)) := by
  induction d with
  | bot =>
      intro s _
      exact (Definable.eq (M := M) (i := 0) (j := 0) rfl).neg.changePred
        (fun ρ => by simp [Fml.eval])
  | equal a b =>
      intro s h
      cases a with
      | constant z => exact z.elim
      | var i =>
          cases b with
          | constant z => exact z.elim
          | var j =>
              exact (Definable.eq (M := M) ((h i).trans (h j).symm)).changePred
                (fun ρ => (M.emb_inj n).eq_iff.symm)
  | mem a b =>
      intro s h
      cases a with
      | constant z => exact z.elim
      | var i =>
          cases b with
          | constant z => exact z.elim
          | var j => exact M.rel_mem n n _ _ (h i) (h j)
  | imp _ _ ih ig =>
      intro s h
      exact (ih s h).imp (ig s h)
  | @ball l a p _ ih =>
      intro s h
      cases a with
      | constant z => exact z.elim
      | var i =>
          obtain ⟨j,hj,gt⟩ := fresh n (Finset.univ.sup s)
          have hj' (k : Fin l) : s k ≠ j :=
            (lt_of_le_of_lt (Finset.le_sup (f := s) (Finset.mem_univ k)) gt).ne
          have hs : ∀ k, level (Fin.snoc (α := fun _ => ℕ) s j k) = n := by
            intro k
            refine Fin.lastCases ?_ (fun u => ?_) k
            · simpa only [Fin.snoc_last] using hj
            · simpa only [Fin.snoc_castSucc] using h u
          have hm := M.rel_mem n n j (s i) hj (h i)
          apply (Definable.all j (hm.imp (ih (Fin.snoc s j) hs))).changePred
          intro ρ
          simp only [update_same, update_ne _ _ (hj' i), M.new_value n s j hj' ρ,
            Fml.eval, Atom.rename, Atom.eval, Fin.snoc_last, Fin.snoc_castSucc]
          exact M.bounded_all n (ρ (s i))
            (fun z => p.eval M.E Empty.elim (Fin.snoc (M.values n s ρ) z))

/-- Supply one more parameter slot for the bounding set. -/
theorem restrict_formula (n : ℕ) {l : ℕ} (t : M.A) (w : Fin l → M.A)
    {φ : Fml Empty (l+1)} (d : Delta0 φ) :
    ∃ c, ∀ x, M.N.mem x c ↔ M.E (M.emb n x) (M.emb n t) ∧
      φ.eval M.E Empty.elim (Fin.snoc (fun i => M.emb n (w i)) (M.emb n x)) := by
  let s : Fin l → ℕ := fun i => Nat.pair n i.val
  let j := Nat.pair n l
  let b := Nat.pair n (l+1)
  let ρ : ℕ → M.A := fun k =>
    if h : (Nat.unpair k).2 < l then w ⟨(Nat.unpair k).2,h⟩ else t
  have pj : level j = n := level_pair n l
  have pb : level b = n := level_pair n (l+1)
  have sj (i : Fin l) : s i ≠ j := by
    intro e
    have eq := congrArg (fun k => (Nat.unpair k).2) e
    simp only [s, j, Nat.unpair_pair] at eq
    exact i.isLt.ne eq
  have bj : b ≠ j := by
    intro e
    have eq := congrArg (fun k => (Nat.unpair k).2) e
    simp [b, j, Nat.unpair_pair] at eq
  have hs : ∀ i, level (Fin.snoc (α := fun _ => ℕ) s j i) = n := by
    intro i
    refine Fin.lastCases ?_ (fun u => ?_) i
    · simpa only [Fin.snoc_last] using pj
    · simp only [Fin.snoc_castSucc, s, level_pair]
  have hb : ρ b = t := by simp [ρ, b, Nat.unpair_pair]
  have hw : M.values n s ρ = fun i => M.emb n (w i) := by
    funext i
    simp [values, s, ρ, Nat.unpair_pair, i.isLt]
  have pred := (M.rel_mem n n j b pj pb).conj (M.translate n d (Fin.snoc s j) hs)
  obtain ⟨c,hc⟩ := pred.collect ρ j
  refine ⟨c,fun x => ?_⟩
  simpa only [update_same, update_ne _ _ bj, hb, M.new_value n s j sj ρ, hw] using hc x

theorem separation : BoundedSeparation M.E := by
  intro l φ d a v
  obtain ⟨n,u,h⟩ := M.common (Fin.snoc v a)
  let t := u (Fin.last l)
  let w : Fin l → M.A := fun i => u i.castSucc
  have ha : a = M.emb n t := by simpa only [Fin.snoc_last] using h (Fin.last l)
  have hv : v = fun i => M.emb n (w i) := by
    funext i
    simpa only [Fin.snoc_castSucc] using h i.castSucc
  obtain ⟨c,hc⟩ := M.restrict_formula n t w d
  refine ⟨M.emb (n+1) c, fun z => ?_⟩
  rw [ha, hv, M.members]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hc x).mp hx
  · rintro ⟨hz,hφ⟩
    obtain ⟨x,rfl⟩ := M.transitive_level n t z hz
    exact ⟨x, (hc x).mpr ⟨hz,hφ⟩, rfl⟩

end BoffaF.NF
