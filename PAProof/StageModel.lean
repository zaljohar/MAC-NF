import PAProof.MacSix

/-! # The structure with a ladder of height r -/

namespace PAProof.Mc
open ExactMac PAProof ExactMac.Internal.Game ExactMac.GraphLimit Internal.Uniform
open ExactMac.Internal (Int Pow LE LT ord)
open StrictHomogeneity.DefinableMaps (pair pair_mem)
attribute [local irreducible] PAProof.pr
variable [G : PAProof.Gnd] [W : Internal.Gnd] [cM : Cd W.M] [dE : DE]

omit G cM dE in
theorem no_self (k : M) : ¬ E k k := by
  intro h
  obtain ⟨y, h1, h2⟩ := W.h.foundation (pair W.h.pair k k) ⟨k, (pair_mem W.h.pair _ _ _).mpr (.inl rfl)⟩
  obtain rfl : y = k := ((pair_mem W.h.pair _ _ _).mp h1).elim id id
  exact h2 _ h ((pair_mem W.h.pair _ _ _).mpr (.inl rfl))
abbrev UU := W.M × PAProof.N
/-- The extra point number j. -/
def xp (k0 : M) (j : N) : UU := (k0, j + 1)
def lev (k0 : M) (i : N) : UU := xp k0 (nm 6 + i)
/-- Membership: the sets keep theirs, the extra point j has the members Mb j,
and the rungs of the ladder are the extra points 6, 7, …. -/
def EE (r : N) (k0 : M) (Mb : N → M → Prop) (u v : UU) : Prop :=
  (∃ x k, u = (x, 0) ∧ v = (k, 0) ∧ E x k) ∨ (∃ x j, u = (x, 0) ∧ v = xp k0 j ∧ Mb j x) ∨
  ∃ i i', u = lev k0 i ∧ v = lev k0 i' ∧ i ≤ r ∧ i' ≤ r ∧ (i' = i ∨ i' = i + 1)
section
variable {r : N} {k0 : M} {Mb : N → M → Prop}
theorem dEE (dMb : Dp fun p : N × M => Mb p.1 p.2) : Dp fun p : UU × UU => EE r k0 Mb p.1 p.2 := by
  unfold EE lev xp; pdf
omit W cM dE in
theorem s0 {j : N} : (0 : N) ≠ j + 1 := (lt_succ.mpr (zero_le' j)).ne
omit cM dE in
theorem xp_inj {i j : N} (h : xp k0 i = xp k0 j) : i = j := add_right_cancel (Prod.mk.inj h).2
omit cM dE in
theorem xp_no {i : N} {x : M} (h : (x, (0 : N)) = xp k0 i) : False := s0 (Prod.mk.inj h).2
omit cM dE in
theorem lev_inj {i j : N} (h : lev k0 i = lev k0 j) : i = j := add_left_cancel (xp_inj h)
omit cM dE in
theorem ee_in {u : UU} {k : M} : EE r k0 Mb u (k, 0) ↔ ∃ x, u = (x, 0) ∧ E x k := by
  constructor
  · rintro (⟨x, k', h1, h2, h⟩ | ⟨x, j, _, h, _⟩ | ⟨i, i', _, h, _⟩)
    · obtain ⟨rfl, _⟩ := Prod.mk.inj h2; exact ⟨x, h1, h⟩
    · exact (xp_no h).elim
    · exact (xp_no h).elim
  · rintro ⟨x, h, h'⟩; exact .inl ⟨x, k, h, rfl, h'⟩
omit cM dE in
theorem ee_x {x : M} {j : N} : EE r k0 Mb (x, 0) (xp k0 j) ↔ Mb j x := by
  constructor
  · rintro (⟨x, k', h1, h2, h⟩ | ⟨x', j', h1, h2, h⟩ | ⟨i, i', h, _⟩)
    · exact (xp_no h2.symm).elim
    · obtain ⟨rfl, _⟩ := Prod.mk.inj h1; rw [xp_inj h2]; exact h
    · exact (xp_no h).elim
  · exact fun h => .inr (.inl ⟨x, j, rfl, rfl, h⟩)
omit W cM dE in
theorem n6 {j : ℕ} (hj : j < 6) {i : N} : nm j ≠ nm 6 + i := fun e => by
  have h : nm j < nm 6 := nm_lt hj
  exact absurd (e ▸ le_add_of_nonneg_right (zero_le' i) : nm 6 ≤ nm j) (not_le.mpr h)
omit cM dE in
theorem ee_q {u : UU} {j : ℕ} (hj : j < 6) : EE r k0 Mb u (xp k0 (nm j)) ↔ ∃ x, u = (x, 0) ∧ Mb (nm j) x := by
  constructor
  · rintro (⟨x, k', h1, h2, h⟩ | ⟨x, j', h1, h2, h⟩ | ⟨i, i', _, h, _⟩)
    · exact (xp_no h2.symm).elim
    · rw [xp_inj h2]; exact ⟨x, h1, h⟩
    · exact (n6 hj (xp_inj h)).elim
  · rintro ⟨x, rfl, h⟩; exact ee_x.mpr h
omit cM dE in
theorem ee_lev {i i' : N} : EE r k0 Mb (lev k0 i) (lev k0 i') ↔ i ≤ r ∧ i' ≤ r ∧ (i' = i ∨ i' = i + 1) := by
  constructor
  · rintro (⟨x, k', h1, h2, h⟩ | ⟨x, j', h1, h2, h⟩ | ⟨a, b, h1, h2, h⟩)
    · exact (xp_no h2.symm).elim
    · exact (xp_no h1.symm).elim
    · rw [lev_inj h1, lev_inj h2]; exact h
  · exact fun h => .inr (.inr ⟨i, i', rfl, rfl, h⟩)
omit cM dE in
theorem ee_self {u : UU} : EE r k0 Mb u u ↔ ∃ i, i ≤ r ∧ u = lev k0 i := by
  constructor
  · rintro (⟨x, k', h1, h2, h⟩ | ⟨x, j', h1, h2, h⟩ | ⟨a, b, h1, h2, h, _⟩)
    · obtain ⟨rfl, _⟩ := Prod.mk.inj (h1.symm.trans h2); exact (no_self _ h).elim
    · exact (xp_no (h1.symm.trans h2)).elim
    · exact ⟨a, h, h1⟩
  · rintro ⟨i, h, rfl⟩; exact ee_lev.mpr ⟨h, h, .inl rfl⟩
omit cM dE in
theorem set_or {i' : N} {u : UU} (h : EE r k0 Mb u (lev k0 i')) (n : ¬ EE r k0 Mb u u) : ∃ x, u = (x, 0) ∧ Mb (nm 6 + i') x := by
  rcases h with ⟨x, k', h1, h2, h⟩ | ⟨x, j', h1, h2, h⟩ | ⟨a, b, h1, h2, h, _⟩
  · exact (xp_no h2.symm).elim
  · rw [xp_inj h2]; exact ⟨x, h1, h⟩
  · exact (n (ee_self.mpr ⟨a, h, h1⟩)).elim
omit cM dE in
theorem two_in {k : M} {u v : UU} : Sentences.Two (EE r k0 Mb) (k, 0) u v ↔ ∃ x y, u = (x, 0) ∧ v = (y, 0) ∧ k = pair W.h.pair x y := by
  constructor
  · intro h
    obtain ⟨x, rfl, hx⟩ := ee_in.mp ((h u).mpr (.inl rfl))
    obtain ⟨y, rfl, hy⟩ := ee_in.mp ((h v).mpr (.inr rfl))
    refine ⟨x, y, rfl, rfl, mext fun z => Iff.trans ?_ (pair_mem W.h.pair x y z).symm⟩
    have := h (z, 0)
    rw [ee_in] at this
    refine ⟨fun k => (this.mp ⟨z, rfl, k⟩).imp (fun e => (Prod.mk.inj e).1) (fun e => (Prod.mk.inj e).1), ?_⟩
    rintro (rfl | rfl)
    exacts [hx, hy]
  · rintro ⟨x, y, rfl, rfl, rfl⟩ z
    rw [ee_in]
    constructor
    · rintro ⟨w, rfl, h⟩; rcases (pair_mem W.h.pair _ _ _).mp h with rfl | rfl
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨_, rfl, (pair_mem W.h.pair _ _ _).mpr (.inl rfl)⟩, ⟨_, rfl, (pair_mem W.h.pair _ _ _).mpr (.inr rfl)⟩]
omit cM dE in
theorem opr_in {w : M} {u v : UU} : OPr (EE r k0 Mb) (w, 0) u v ↔ ∃ x y, u = (x, 0) ∧ v = (y, 0) ∧ w = ord x y := by
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    obtain ⟨a, b, rfl, rfl, rfl⟩ := two_in.mp h3
    obtain ⟨x, y, rfl, rfl, rfl⟩ := two_in.mp h2
    obtain ⟨x', y', e, e', k⟩ := two_in.mp h1
    refine ⟨x, y, rfl, rfl, ?_⟩
    rw [k, ← (Prod.mk.inj e).1, ← (Prod.mk.inj e').1]; rfl
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    exact ⟨(pair W.h.pair x x, 0), (pair W.h.pair x y, 0), two_in.mpr ⟨_, _, rfl, rfl, rfl⟩, two_in.mpr ⟨_, _, rfl, rfl, rfl⟩,
      two_in.mpr ⟨_, _, rfl, rfl, rfl⟩⟩
omit cM dE in
theorem tri_in {j : ℕ} (hj : j < 6) {a b c : UU} : Tri3 (EE r k0 Mb) (xp k0 (nm j)) a b c ↔
    ∃ x y z, a = (x, 0) ∧ b = (y, 0) ∧ c = (z, 0) ∧ Mb (nm j) (ord x (ord y z)) := by
  constructor
  · rintro ⟨w, h1, v, h2, h3⟩
    obtain ⟨w, rfl, hw⟩ := (ee_q hj).mp h1
    obtain ⟨x, v, rfl, rfl, rfl⟩ := opr_in.mp h2
    obtain ⟨y, z, rfl, rfl, rfl⟩ := opr_in.mp h3
    exact ⟨x, y, z, rfl, rfl, rfl, hw⟩
  · rintro ⟨x, y, z, rfl, rfl, rfl, h⟩
    exact ⟨_, (ee_q hj).mpr ⟨_, rfl, h⟩, (ord y z, 0), opr_in.mpr ⟨_, _, rfl, rfl, rfl⟩, opr_in.mpr ⟨_, _, rfl, rfl, rfl⟩⟩
omit cM dE in
theorem rung {l l' : UU} (h : Rung (EE r k0 Mb) l' l) : ∃ i, i + 1 ≤ r ∧ l' = lev k0 i ∧ l = lev k0 (i+1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨i, hi, rfl⟩ := ee_self.mp h1; obtain ⟨j, hj, rfl⟩ := ee_self.mp h2
  obtain ⟨_, _, rfl | rfl⟩ := ee_lev.mp h3
  · exact (h4 rfl).elim
  · exact ⟨j, hi, rfl, rfl⟩
/-- Fewer than s rungs below u. -/
def HH (r : N) (k0 : M) (s : N) (u : UU) : Prop := (∃ i, i ≤ r ∧ u = lev k0 i ∧ i < s) ∨ ((¬ ∃ i, i ≤ r ∧ u = lev k0 i) ∧ s ≠ 0)
theorem ht : Ht (EE r k0 Mb) (HH r k0) := by
  refine ⟨by unfold HH lev xp; pdf, ?_, fun s u => ?_⟩
  · rintro u (⟨i, _, _, h⟩ | ⟨_, h⟩)
    · exact absurd h (not_lt.mpr (zero_le' i))
    · exact h rfl
  · by_cases hu : ∃ i, i ≤ r ∧ u = lev k0 i
    · obtain ⟨i, hi, rfl⟩ := hu
      constructor
      · rintro (⟨i', _, e, h⟩ | ⟨h, _⟩)
        · obtain rfl := lev_inj e
          intro y h1 h2 h3
          obtain ⟨j, _, rfl, e⟩ := rung ⟨ee_self.mpr ⟨i, hi, rfl⟩, h2, h1, h3⟩
          obtain rfl := lev_inj e
          exact .inl ⟨j, (lt_succ.mpr le_rfl).le.trans hi, rfl, lt_iff.mpr (lt_succ.mp h)⟩
        · exact (h ⟨i, hi, rfl⟩).elim
      · intro h
        refine .inl ⟨i, hi, rfl, ?_⟩
        rcases cases i with rfl | ⟨j, rfl⟩
        · exact lt_succ.mpr (zero_le' s)
        · have hj := (lt_succ.mpr (le_refl j)).le.trans hi
          rcases h (lev k0 j) (ee_lev.mpr ⟨hj, hi, .inr rfl⟩) (ee_self.mpr ⟨j, hj, rfl⟩)
            (fun e => (lt_succ.mpr (le_refl j)).ne (lev_inj e)) with ⟨j', _, e, k⟩ | ⟨k, _⟩
          · rw [lev_inj e]; exact add_lt_add_left k 1
          · exact (k ⟨j, hj, rfl⟩).elim
    · refine ⟨fun _ y h1 h2 _ => ?_, fun _ => .inr ⟨hu, s0.symm⟩⟩
      obtain ⟨j, hj, rfl⟩ := ee_self.mp h2
      rcases h1 with ⟨x, _, e, _⟩ | ⟨x, _, e, _⟩ | ⟨_, i, _, e, _, hi, _⟩
      · exact (xp_no e.symm).elim
      · exact (xp_no e.symm).elim
      · exact (hu ⟨i, hi, e⟩).elim
theorem top {x : UU} (h : Top (EE r k0 Mb) x) : ∀ s ≤ r, ¬ HH r k0 s x := by
  obtain ⟨i, hi, rfl⟩ := ee_self.mp h.1
  obtain rfl : i = r := by
    by_contra n
    have l := lt_iff.mp (lt_of_le_of_ne hi n)
    exact (lt_succ.mpr (le_refl i)).ne (lev_inj (h.2 _ (ee_self.mpr ⟨_, l, rfl⟩) (ee_lev.mpr ⟨hi, l, .inr rfl⟩)))
  rintro s hs (⟨j, _, e, h⟩ | ⟨h, _⟩)
  · rw [← lev_inj e] at h; exact absurd hs (not_le.mpr h)
  · exact h ⟨i, le_rfl, rfl⟩
omit cM dE in
theorem top_lev : Top (EE r k0 Mb) (lev k0 r) := by
  refine ⟨ee_self.mpr ⟨r, le_rfl, rfl⟩, fun y h1 h2 => ?_⟩
  obtain ⟨i, hi, rfl⟩ := ee_self.mp h1
  obtain ⟨_, _, e | e⟩ := ee_lev.mp h2
  · rw [e]
  · exact absurd (e ▸ hi) (not_le.mpr (lt_succ.mpr le_rfl))
end

/-! ## The members of the extra points -/
section
variable {X Y : Type} [Int X] [Int Y]
/-- A set with a tag. -/
noncomputable def tg' {A : Type} [Int A] (i : ℕ) (a : A) : M := ord (Int.el (ExactMac.Internal.num i)) (Int.el a)
omit G cM dE in
theorem tg'_inj {A B : Type} [Int A] [Int B] {i j : ℕ} {a : A} {b : B} (h : tg' i a = tg' j b) : i = j ∧ Int.el a = Int.el b := by
  obtain ⟨h1, h2⟩ := Internal.ord_inj h
  exact ⟨ExactMac.Internal.num_inj (Int.inj h1), h2⟩
omit G cM dE in
theorem tg'_eq {A : Type} [Int A] {i : ℕ} {a b : A} (h : tg' i a = tg' i b) : a = b := Int.inj (tg'_inj h).2
@[pdf] theorem Df.tg'' {A Z : Type} [Int A] [Cd A] [Nc A] [Cd Z] {i : ℕ} {f : Z → A} (h : Df f) : Df fun z => tg' i (f z) := by
  unfold tg'; pdf

variable (z : Pow (Nn × Cf Tri Y × Cf Tri Y)) (p p' : Tri) (s : ISys X) (J : Pow (X × Y)) (J' : Pow (Pow X × Y)) (r : N)
def TT (k : M) : Prop := (∃ (b : Pow X) (x : X), k = ord (tg' 1 b) (ord (tg' 0 x) (tg' 0 x)) ∧ b x) ∨
  (∃ (a : Pow (X × X)) (x y : X), k = ord (tg' 2 a) (ord (tg' 0 x) (tg' 0 y)) ∧ a (x, y)) ∨
  ∃ (q : Pow (Pow X × Pow X)) (b c : Pow X), k = ord (tg' 3 q) (ord (tg' 1 b) (tg' 1 c)) ∧ q (b, c)
def MM (k : M) : Prop := (∃ (c : Cf Tri Y × Cf Tri Y) (x : X) (b : Pow X), k = ord (tg' 4 c) (ord (tg' 0 x) (tg' 1 b)) ∧
    s.B b ∧ MP J J' c.1 c.2 x b) ∨
  ∃ (c : Cf Tri Y × Cf Tri Y) (a : Pow (X × X)) (q : Pow (Pow X × Pow X)), k = ord (tg' 4 c) (ord (tg' 2 a) (tg' 3 q)) ∧
    MR s J J' c.1 c.2 a q
def Mb (j : N) (k : M) : Prop := (j = nm 0 ∧ ∃ x : X, k = tg' 0 x) ∨ (j = nm 1 ∧ ∃ b : Pow X, s.B b ∧ k = tg' 1 b) ∨
  (j = nm 2 ∧ ∃ a : Pow (X × X), s.R a ∧ k = tg' 2 a) ∨ (j = nm 3 ∧ ∃ q : Pow (Pow X × Pow X), s.Q q ∧ k = tg' 3 q) ∨
  (j = nm 4 ∧ TT (X := X) k) ∨ (j = nm 5 ∧ MM s J J' k) ∨
  ∃ i, j = nm 6 + i ∧ ∃ c : Cf Tri Y × Cf Tri Y, Ps z p p' (nu i) c.1 c.2 ∧ k = tg' 4 c
theorem dPs : Dp fun q : Nn × Cf Tri Y × Cf Tri Y => Ps z p p' q.1 q.2.1 q.2.2 := by
  refine Dp.congr (P := fun q : Nn × Cf Tri Y × Cf Tri Y => z (q.1, q.2.1, q.2.2) ∧ q.2.1.1 = p ∧ q.2.2.1 = p' ∧ Fn q.2.1 ∧ Fn q.2.2 ∧
    ∀ a, LT a q.1 → Un q.2.1 a ∧ Un q.2.2 a) (by unfold Fn Un; pdf) fun q => ?_
  exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩
theorem dMP : Dp fun q : (Cf Tri Y × Cf Tri Y) × X × Pow X => MP J J' q.1.1 q.1.2 q.2.1 q.2.2 := by unfold MP; pdf
theorem dMR : Dp fun q : (Cf Tri Y × Cf Tri Y) × Pow (X × X) × Pow (Pow X × Pow X) => MR s J J' q.1.1 q.1.2 q.2.1 q.2.2 := by
  unfold MR; pdf
theorem dMb : Dp fun q : N × M => Mb z p p' s J J' q.1 q.2 := by
  have h1 := dPs z p p'; have h2 := dMP J J'; have h3 := dMR s J J'
  have k1 : ∀ {Z : Type} [Cd Z] {i : Z → N} {c : Z → Cf Tri Y × Cf Tri Y}, Df i → Df c → Dp fun w => Ps z p p' (nu (i w)) (c w).1 (c w).2 :=
    fun {Z} _ {i c} hi hc => h1.comp (f := fun w : Z => (nu (i w), (c w).1, (c w).2)) (by pdf)
  have k2 : ∀ {Z : Type} [Cd Z] {c : Z → Cf Tri Y × Cf Tri Y} {x : Z → X} {b : Z → Pow X}, Df c → Df x → Df b →
      Dp fun w => MP J J' (c w).1 (c w).2 (x w) (b w) :=
    fun {Z} _ {c x b} hc hx hb => h2.comp (f := fun w : Z => (c w, x w, b w)) (by pdf)
  have k3 : ∀ {Z : Type} [Cd Z] {c : Z → Cf Tri Y × Cf Tri Y} {x : Z → Pow (X × X)} {b : Z → Pow (Pow X × Pow X)}, Df c → Df x → Df b →
      Dp fun w => MR s J J' (c w).1 (c w).2 (x w) (b w) :=
    fun {Z} _ {c x b} hc hx hb => h3.comp (f := fun w : Z => (c w, x w, b w)) (by pdf)
  have m : Dp fun k : M => MM s J J' k := by
    unfold MM
    exact .or (.ex (.ex (.ex (.and (by pdf) (.and (by pdf) (k2 (by pdf) (by pdf) (by pdf))))))) 
      (.ex (.ex (.ex (.and (by pdf) (k3 (by pdf) (by pdf) (by pdf))))))
  have l : Dp fun q : N × M => ∃ i, q.1 = nm 6 + i ∧ ∃ c : Cf Tri Y × Cf Tri Y, Ps z p p' (nu i) c.1 c.2 ∧ q.2 = tg' 4 c :=
    .ex (.and (by pdf) (.ex (.and (k1 (by pdf) (by pdf)) (by pdf))))
  unfold Mb TT
  exact .or (by pdf) (.or (by pdf) (.or (by pdf) (.or (by pdf) (.or (by pdf) (.or (.and (by pdf) (m.comp Df.snd0)) l)))))
end
end PAProof.Mc
