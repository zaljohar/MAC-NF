import ExactMac.Typed.Base
import BoffaF.FullNF

/-!
# A short finite list from which stratified comprehension follows by an easy recursion

`FinList E` consists of fourteen sentences in the language of set theory.
Each is a single stratified existence statement, or Extensionality.
-/

namespace ShortList
variable {A : Type} (E : A → A → Prop)

/-- u = {x}. -/
def Sg (u x : A) : Prop := ∀ z, E z u ↔ z = x
/-- p = (x,y), Kuratowski's pair {{x},{x,y}}. -/
def Pr (p x y : A) : Prop := ∀ z, E z p ↔ Sg E z x ∨ ∀ w, E w z ↔ w = x ∨ w = y
/-- a(c) = y : among the pairs (c,·) exactly (c,y) belongs to a. -/
def Val (a c y : A) : Prop := ∀ y', (∃ p, Pr E p c y' ∧ E p a) ↔ y' = y
/-- b = a[c := y]. -/
def Upd (b a c y : A) : Prop := ∀ p, E p b ↔ (E p a ∧ ¬ ∃ z, Pr E p c z) ∨ Pr E p c y

/-- The short list. -/
structure FinList : Prop where
  ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y
  empty : ∃ X, ∀ z, ¬ E z X
  two : ∀ x y, ∃ u, ∀ w, E w u ↔ w = x ∨ w = y
  pair : ∀ x y, ∃ p, Pr E p x y
  upd : ∀ a c y, ∃ b, Upd E b a c y
  imp : ∀ s t, ∃ X, ∀ a, E a X ↔ (E a s → E a t)
  equal : ∀ c d, ∃ X, ∀ a, E a X ↔ ∃ y, Val E a c y ∧ Val E a d y
  start : ∃ X, ∀ p, E p X ↔ ∃ x y u, Sg E u x ∧ E x y ∧ Pr E p u y
  raise : ∀ e, ∃ X, ∀ p, E p X ↔
    ∃ u v q u' v', Pr E q u v ∧ E q e ∧ Sg E u' u ∧ Sg E v' v ∧ Pr E p u' v'
  member : ∀ e c d, ∃ X, ∀ a, E a X ↔ ∃ u v p, Val E a c u ∧ Val E a d v ∧ Pr E p u v ∧ E p e
  image : ∀ k, ∃ X, ∀ z, E z X ↔ ∃ u, E u k ∧ Sg E z u
  every : ∀ k s c, ∃ X, ∀ a, E a X ↔ ∀ y, E y k → ∀ b, Upd E b a c y → E b s
  slice : ∀ a c s, ∃ X, ∀ y, E y X ↔ ∃ b, Upd E b a c y ∧ E b s
  lower : ∀ s, ∃ X, ∀ x, E x X ↔ ∃ u, Sg E u x ∧ E u s

/-! ## From the list to every stratified formula -/

namespace FinList
variable {E} (h : FinList E)
include h

theorem sg_ex (x : A) : ∃ u, Sg E u x := (h.two x x).imp fun u k z => (k z).trans (or_self_iff)
noncomputable def si (x : A) : A := Classical.choose (h.sg_ex x)
theorem mem_si (x z : A) : E z (h.si x) ↔ z = x := Classical.choose_spec (h.sg_ex x) z
theorem sg_iff {u x : A} : Sg E u x ↔ u = h.si x :=
  ⟨fun k => h.ext _ _ fun z => (k z).trans (h.mem_si x z).symm, fun e => e ▸ h.mem_si x⟩
theorem si_inj {x y : A} (e : h.si x = h.si y) : x = y :=
  (h.mem_si y x).mp (e ▸ (h.mem_si x x).mpr rfl)
noncomputable def pr (x y : A) : A := Classical.choose (h.pair x y)
theorem pr_spec (x y : A) : Pr E (h.pr x y) x y := Classical.choose_spec (h.pair x y)
theorem pr_iff {p x y : A} : Pr E p x y ↔ p = h.pr x y :=
  ⟨fun k => h.ext _ _ fun z => (k z).trans (h.pr_spec x y z).symm, fun e => e ▸ h.pr_spec x y⟩

theorem pr_inj {x y x' y' : A} (e : h.pr x y = h.pr x' y') : x = x' ∧ y = y' := by
  have m : ∀ z, (Sg E z x ∨ ∀ w, E w z ↔ w = x ∨ w = y) ↔ (Sg E z x' ∨ ∀ w, E w z ↔ w = x' ∨ w = y') :=
    fun z => (h.pr_spec x y z).symm.trans ((iff_of_eq (congrArg (E z) e)).trans (h.pr_spec x' y' z))
  have hx : x = x' := by
    rcases (m (h.si x)).mp (.inl (h.mem_si x)) with k | k
    · exact ((h.mem_si x x').mp ((k x').mpr rfl)).symm
    · exact ((h.mem_si x x').mp ((k x').mpr (.inl rfl))).symm
  subst hx
  refine ⟨rfl, ?_⟩
  obtain ⟨u, hu⟩ := h.two x y
  obtain ⟨u', hu'⟩ := h.two x y'
  have a : y = x ∨ y = y' := by
    rcases (m u).mp (.inr hu) with k | k
    · exact .inl ((k y).mp ((hu y).mpr (.inr rfl)))
    · exact (k y).mp ((hu y).mpr (.inr rfl))
  have b : y' = x ∨ y' = y := by
    rcases (m u').mpr (.inr hu') with k | k
    · exact .inl ((k y').mp ((hu' y').mpr (.inr rfl)))
    · exact (k y').mp ((hu' y').mpr (.inr rfl))
  rcases a with a | a
  · rcases b with b | b
    · exact a.trans b.symm
    · exact b.symm
  · exact a

/-- The constants ∅, {∅}, {{∅}}, ... -/
noncomputable def c : ℕ → A
  | 0 => Classical.choose h.empty
  | n+1 => h.si (c n)
theorem c_inj : ∀ {i j}, h.c i = h.c j → i = j
  | 0, 0, _ => rfl
  | 0, j+1, e => (Classical.choose_spec h.empty (h.c j) (by
      change E _ (h.c 0); rw [e]; exact (h.mem_si _ _).mpr rfl)).elim
  | i+1, 0, e => (Classical.choose_spec h.empty (h.c i) (by
      change E _ (h.c 0); rw [← e]; exact (h.mem_si _ _).mpr rfl)).elim
  | _+1, _+1, e => congrArg Nat.succ (c_inj (h.si_inj e))

/-- The k-fold singleton. -/
noncomputable def up : ℕ → A → A
  | 0, x => x
  | k+1, x => h.si (up k x)
theorem up_inj : ∀ {k x y}, h.up k x = h.up k y → x = y
  | 0, _, _, e => e
  | _+1, _, _, e => up_inj (h.si_inj e)

theorem val_iff {a c y : A} : Val E a c y ↔ ∀ y', E (h.pr c y') a ↔ y' = y := by
  unfold Val
  refine forall_congr' fun y' => iff_congr ?_ Iff.rfl
  exact ⟨fun ⟨p, k, l⟩ => h.pr_iff.mp k ▸ l, fun k => ⟨_, h.pr_spec _ _, k⟩⟩
theorem val_uniq {a c y z : A} (k : Val E a c y) (l : Val E a c z) : y = z :=
  (h.val_iff.mp l y).mp ((h.val_iff.mp k y).mpr rfl)
theorem upd_uniq {b b' a c y : A} (k : Upd E b a c y) (l : Upd E b' a c y) : b = b' :=
  h.ext _ _ fun p => (k p).trans (l p).symm
theorem upd_same {b a c y : A} (k : Upd E b a c y) : Val E b c y := h.val_iff.mpr fun y' => by
  rw [k]
  constructor
  · rintro (⟨_, l⟩ | l)
    · exact (l ⟨y', h.pr_spec _ _⟩).elim
    · exact (h.pr_inj (h.pr_iff.mp l)).2
  · rintro rfl; exact .inr (h.pr_spec _ _)
theorem upd_ne {b a c d y z : A} (k : Upd E b a c y) (ne : d ≠ c) (l : Val E a d z) : Val E b d z :=
  h.val_iff.mpr fun y' => by
    rw [k, ← h.val_iff.mp l y']
    constructor
    · rintro (⟨l, _⟩ | l)
      · exact l
      · exact (ne (h.pr_inj (h.pr_iff.mp l)).1).elim
    · exact fun l => .inl ⟨l, fun ⟨z, q⟩ => ne (h.pr_inj (h.pr_iff.mp q)).1⟩

/-- Membership between iterated singletons. -/
theorem levels (k : ℕ) : ∃ e, ∀ x y, E (h.pr (h.up (k+1) x) (h.up k y)) e ↔ E x y := by
  induction k with
  | zero =>
    obtain ⟨e, he⟩ := h.start
    refine ⟨e, fun x y => (he _).trans ⟨?_, fun k => ⟨x, y, _, h.mem_si x, k, h.pr_spec _ _⟩⟩⟩
    rintro ⟨x', y', u, k1, k2, k3⟩
    obtain ⟨e1, e2⟩ := h.pr_inj (h.pr_iff.mp k3)
    obtain rfl : x = x' := h.si_inj (e1.trans (h.sg_iff.mp k1))
    obtain rfl : y = y' := e2
    exact k2
  | succ k ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨f, hf⟩ := h.raise e
    refine ⟨f, fun x y => (hf _).trans ⟨?_, fun l =>
      ⟨_, _, _, _, _, h.pr_spec _ _, (he x y).mpr l, h.mem_si _, h.mem_si _, h.pr_spec _ _⟩⟩⟩
    rintro ⟨u, v, q, u', v', k1, k2, k3, k4, k5⟩
    obtain ⟨e1, e2⟩ := h.pr_inj (h.pr_iff.mp k5)
    obtain rfl := h.si_inj (e1.trans (h.sg_iff.mp k3))
    obtain rfl := h.si_inj (e2.trans (h.sg_iff.mp k4))
    rw [h.pr_iff.mp k1] at k2; exact (he x y).mp k2

/-- The set of all k-fold singletons. -/
theorem range (k : ℕ) : ∃ K, ∀ z, E z K ↔ ∃ x, z = h.up k x := by
  induction k with
  | zero =>
    obtain ⟨V, hV⟩ := h.imp (h.c 0) (h.c 0)
    exact ⟨V, fun z => (hV z).trans ⟨fun _ => ⟨z, rfl⟩, fun _ => id⟩⟩
  | succ k ih =>
    obtain ⟨K, hK⟩ := ih
    obtain ⟨X, hX⟩ := h.image K
    refine ⟨X, fun z => (hX z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨u, k1, k2⟩
      obtain ⟨x, rfl⟩ := (hK u).mp k1; exact ⟨x, h.sg_iff.mp k2⟩
    · rintro ⟨x, rfl⟩; exact ⟨_, (hK _).mpr ⟨x, rfl⟩, h.mem_si _⟩

open StrictHomogeneity StrictHomogeneity.CoherentTagged StrictHomogeneity.WeakBoffa

/-- The recursion on the formula. The set s decides φ on every a that
stores the values of the variables, raised to one common type N. -/
theorem decide {l : ℕ} (φ : Fml Empty l) {τ : Fin l → ℤ} (t : Typed none φ τ) :
    ∃ N0 : ℤ, ∀ N ≥ N0, ∃ s, ∀ (a : A) (v : Fin l → A),
      (∀ i : Fin l, Val E a (h.c i) (h.up (N - τ i).toNat (v i))) →
        (E a s ↔ φ.eval E Empty.elim v) := by
  induction φ with
  | bot => exact ⟨0, fun _ _ => ⟨h.c 0, fun a v _ =>
      iff_of_false (Classical.choose_spec h.empty a) id⟩⟩
  | equal x y =>
    cases x with
    | constant z => exact z.elim
    | var i => cases y with
      | constant z => exact z.elim
      | var j =>
        have t : τ i = τ j := t
        refine ⟨0, fun N _ => ?_⟩
        obtain ⟨s, hs⟩ := h.equal (h.c i) (h.c j)
        refine ⟨s, fun a v hv => (hs a).trans ?_⟩
        change _ ↔ v i = v j
        constructor
        · rintro ⟨y, k1, k2⟩
          have := (h.val_uniq (hv i) k1).trans (h.val_uniq k2 (hv j))
          rw [t] at this; exact h.up_inj this
        · intro e; refine ⟨_, hv i, ?_⟩; rw [t, e]; exact hv j
  | mem x y =>
    cases x with
    | constant z => exact z.elim
    | var i => cases y with
      | constant z => exact z.elim
      | var j =>
        have t : τ j = τ i + 1 := t
        refine ⟨τ j, fun N hN => ?_⟩
        obtain ⟨e, he⟩ := h.levels (N - τ j).toNat
        obtain ⟨s, hs⟩ := h.member e (h.c i) (h.c j)
        refine ⟨s, fun a v hv => (hs a).trans ?_⟩
        have q : (N - τ i).toNat = (N - τ j).toNat + 1 := by omega
        have hi := hv i
        rw [q] at hi
        refine Iff.trans ?_ (he (v i) (v j))
        constructor
        · rintro ⟨u, w, p, k1, k2, k3, k4⟩
          rw [h.pr_iff.mp k3, ← h.val_uniq hi k1, ← h.val_uniq (hv j) k2] at k4; exact k4
        · exact fun k => ⟨_, _, _, hi, hv j, h.pr_spec _ _, k⟩
  | imp p q ih ig =>
    obtain ⟨n1, h1⟩ := ih t.1
    obtain ⟨n2, h2⟩ := ig t.2
    refine ⟨max n1 n2, fun N hN => ?_⟩
    obtain ⟨s1, k1⟩ := h1 N (le_trans (le_max_left _ _) hN)
    obtain ⟨s2, k2⟩ := h2 N (le_trans (le_max_right _ _) hN)
    obtain ⟨s, hs⟩ := h.imp s1 s2
    exact ⟨s, fun a v hv => (hs a).trans (imp_congr (k1 a v hv) (k2 a v hv))⟩
  | @all l p ih =>
    obtain ⟨t0, _, t1⟩ := t
    obtain ⟨n1, h1⟩ := ih t1
    refine ⟨n1, fun N hN => ?_⟩
    obtain ⟨s1, k1⟩ := h1 N hN
    obtain ⟨K, hK⟩ := h.range (N - t0).toNat
    obtain ⟨s, hs⟩ := h.every K s1 (h.c l)
    refine ⟨s, fun a v hv => (hs a).trans ?_⟩
    have store : ∀ x b, Upd E b a (h.c l) (h.up (N - t0).toNat x) →
        ∀ i : Fin (l+1), Val E b (h.c i) (h.up (N - Fin.snoc (α := fun _ => ℤ) τ t0 i).toNat
          (Fin.snoc (α := fun _ => A) v x i)) := by
      intro x b hb i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last, Fin.val_last]; exact h.upd_same hb
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact h.upd_ne hb (fun e => absurd (h.c_inj e) (Nat.ne_of_lt j.isLt)) (hv j)
    constructor
    · intro k x
      obtain ⟨b, hb⟩ := h.upd a (h.c l) (h.up (N - t0).toNat x)
      exact (k1 b _ (store x b hb)).mp (k _ ((hK _).mpr ⟨x, rfl⟩) b hb)
    · intro k y hy b hb
      obtain ⟨x, rfl⟩ := (hK y).mp hy
      exact (k1 b _ (store x b hb)).mpr (k x)

/-- Removing k singletons. -/
theorem lowers (k : ℕ) (s : A) : ∃ X, ∀ x, E x X ↔ E (h.up k x) s := by
  induction k generalizing s with
  | zero => exact ⟨s, fun _ => Iff.rfl⟩
  | succ k ih =>
    obtain ⟨s', hs⟩ := h.lower s
    obtain ⟨X, hX⟩ := ih s'
    refine ⟨X, fun x => (hX x).trans ((hs _).trans ⟨?_, fun l => ⟨_, h.mem_si _, l⟩⟩)⟩
    rintro ⟨u, k1, k2⟩; rw [h.sg_iff.mp k1] at k2; exact k2

/-- Some a stores any finite list of values. -/
theorem store (f : ℕ → A) (m : ℕ) : ∃ a, ∀ i < m, Val E a (h.c i) (f i) := by
  induction m with
  | zero => exact ⟨h.c 0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := h.upd a (h.c m) (f m)
    refine ⟨b, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with k | rfl
    · exact h.upd_ne hb (fun e => absurd (h.c_inj e) (Nat.ne_of_lt k)) (ha i k)
    · exact h.upd_same hb

/-- The short list has every stratified comprehension axiom with parameters. -/
theorem full : NFModel E := by
  refine ⟨⟨h.c 0⟩, h.ext, ?_⟩
  rintro l φ ⟨τ, t⟩ w
  obtain ⟨N, hN⟩ := h.decide φ t
  obtain ⟨s, hs⟩ := hN N le_rfl
  let r : Fin (l+1) → ℕ := fun i => (N - τ i).toNat
  obtain ⟨a, ha⟩ := h.store (fun i => if e : i < l then h.up (r ⟨i, by omega⟩) (w ⟨i, e⟩) else h.c 0) l
  obtain ⟨Y, hY⟩ := h.slice a (h.c l) s
  obtain ⟨X, hX⟩ := h.lowers (r (Fin.last l)) Y
  refine ⟨X, fun x => (hX x).trans ((hY _).trans ?_)⟩
  have st : ∀ b, Upd E b a (h.c l) (h.up (r (Fin.last l)) x) →
      ∀ i : Fin (l+1), Val E b (h.c i) (h.up (N - τ i).toNat (Fin.snoc (α := fun _ => A) w x i)) := by
    intro b hb i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Fin.val_last]; exact h.upd_same hb
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      refine h.upd_ne hb (fun e => absurd (h.c_inj e) (Nat.ne_of_lt j.isLt)) ?_
      have := ha j j.isLt
      simp only [j.isLt, dif_pos] at this
      exact this
  constructor
  · rintro ⟨b, hb, k⟩; exact (hs b _ (st b hb)).mp k
  · intro k
    obtain ⟨b, hb⟩ := h.upd a (h.c l) (h.up (r (Fin.last l)) x)
    exact ⟨b, hb, (hs b _ (st b hb)).mpr k⟩
end FinList

end ShortList
