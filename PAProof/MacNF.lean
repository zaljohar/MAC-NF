import PAProof.StageModel
import PAProof.Sep

/-! # Mac → six axioms → NF, and the reverse, in every model of PA -/

namespace PAProof.Mc
open ExactMac PAProof ExactMac.Internal.Game ExactMac.GraphLimit Internal.Uniform
open ExactMac.Internal (Int Pow LE LT ord)
attribute [local irreducible] PAProof.pr
variable [G : PAProof.Gnd] [W : Internal.Gnd] [cM : Cd W.M] [dE : DE]

section
variable {X Y : Type} [Int X] [Int Y]
variable (z : Pow (Nn × Cf Tri Y × Cf Tri Y)) (p p' : Tri) (s : ISys X) (J : Pow (X × Y)) (J' : Pow (Pow X × Y)) (r : N)
omit cM dE in
theorem nn {i j : ℕ} (h : i ≠ j) : (nm i : N) ≠ nm j := fun e => h (nm_inj e)
theorem mb0 (k : M) : Mb z p p' s J J' (nm 0) k ↔ ∃ x : X, k = tg' 0 x := by
  have a : ∀ i, nm 0 ≠ nm 6 + (i : N) := fun i => n6 (by decide)
  simp only [Mb, a, nn (show 0 ≠ 1 by decide), nn (show 0 ≠ 2 by decide), nn (show 0 ≠ 3 by decide), nn (show 0 ≠ 4 by decide), nn (show 0 ≠ 5 by decide), true_and, false_and, false_or, or_false, exists_false]
theorem mb1 (k : M) : Mb z p p' s J J' (nm 1) k ↔ ∃ b : Pow X, s.B b ∧ k = tg' 1 b := by
  have a : ∀ i, nm 1 ≠ nm 6 + (i : N) := fun i => n6 (by decide)
  simp only [Mb, a, nn (show 1 ≠ 0 by decide), nn (show 1 ≠ 2 by decide), nn (show 1 ≠ 3 by decide), nn (show 1 ≠ 4 by decide), nn (show 1 ≠ 5 by decide), true_and, false_and, false_or, or_false, exists_false]
theorem mb2 (k : M) : Mb z p p' s J J' (nm 2) k ↔ ∃ a : Pow (X × X), s.R a ∧ k = tg' 2 a := by
  have a : ∀ i, nm 2 ≠ nm 6 + (i : N) := fun i => n6 (by decide)
  simp only [Mb, a, nn (show 2 ≠ 0 by decide), nn (show 2 ≠ 1 by decide), nn (show 2 ≠ 3 by decide), nn (show 2 ≠ 4 by decide), nn (show 2 ≠ 5 by decide), true_and, false_and, false_or, or_false, exists_false]
theorem mb3 (k : M) : Mb z p p' s J J' (nm 3) k ↔ ∃ q : Pow (Pow X × Pow X), s.Q q ∧ k = tg' 3 q := by
  have a : ∀ i, nm 3 ≠ nm 6 + (i : N) := fun i => n6 (by decide)
  simp only [Mb, a, nn (show 3 ≠ 0 by decide), nn (show 3 ≠ 1 by decide), nn (show 3 ≠ 2 by decide), nn (show 3 ≠ 4 by decide), nn (show 3 ≠ 5 by decide), true_and, false_and, false_or, or_false, exists_false]
theorem mb4 (k : M) : Mb z p p' s J J' (nm 4) k ↔ TT (X := X) k := by
  have a : ∀ i, nm 4 ≠ nm 6 + (i : N) := fun i => n6 (by decide)
  simp only [Mb, a, nn (show 4 ≠ 0 by decide), nn (show 4 ≠ 1 by decide), nn (show 4 ≠ 2 by decide), nn (show 4 ≠ 3 by decide), nn (show 4 ≠ 5 by decide), true_and, false_and, false_or, or_false, exists_false]
theorem mb5 (k : M) : Mb z p p' s J J' (nm 5) k ↔ MM s J J' k := by
  have a : ∀ i, nm 5 ≠ nm 6 + (i : N) := fun i => n6 (by decide)
  simp only [Mb, a, nn (show 5 ≠ 0 by decide), nn (show 5 ≠ 1 by decide), nn (show 5 ≠ 2 by decide), nn (show 5 ≠ 3 by decide), nn (show 5 ≠ 4 by decide), true_and, false_and, false_or, or_false, exists_false]
theorem mb6 (i : N) (k : M) : Mb z p p' s J J' (nm 6 + i) k ↔ ∃ c : Cf Tri Y × Cf Tri Y, Ps z p p' (nu i) c.1 c.2 ∧ k = tg' 4 c := by
  have a : ∀ j < 6, nm 6 + i ≠ nm j := fun i h => (n6 h).symm
  simp only [Mb, a 0 (by decide), a 1 (by decide), a 2 (by decide), a 3 (by decide), a 4 (by decide), a 5 (by decide), false_and, false_or]
  constructor
  · rintro ⟨j, e, h⟩; rwa [add_left_cancel e]
  · exact fun h => ⟨i, rfl, h⟩

variable (k0 : M)
/-- Membership in the structure. -/
abbrev Ev : UU → UU → Prop := EE r k0 (Mb z p p' s J J')
abbrev q' (j : ℕ) : UU := xp k0 (nm j)
theorem pres (l l' : UU) : Pres (Hm (Ev z p p' s J J' r k0) (q' k0 0) (q' k0 1) (q' k0 2) (q' k0 3) (q' k0 4) (q' k0 5) l l') s
    (fun x => (tg' 0 x, 0)) (fun x => (tg' 1 x, 0)) (fun x => (tg' 2 x, 0)) (fun x => (tg' 3 x, 0)) := by
  have fst : ∀ {a b : M}, ((a, 0) : UU) = (b, 0) → a = b := fun h => (Prod.mk.inj h).1
  have s0 : ∀ u, Ev z p p' s J J' r k0 u (q' k0 0) ↔ ∃ x : X, u = (tg' 0 x, 0) := fun u => (ee_q (by decide)).trans
    ⟨fun ⟨x, e, h⟩ => by obtain ⟨y, k⟩ := (mb0 z p p' s J J' x).mp h; exact ⟨y, by rw [e, k]⟩, fun ⟨y, h⟩ => ⟨_, h, (mb0 z p p' s J J' _).mpr ⟨y, rfl⟩⟩⟩
  have s1 : ∀ u, Ev z p p' s J J' r k0 u (q' k0 1) ↔ ∃ x : Pow X, s.B x ∧ u = (tg' 1 x, 0) := fun u => (ee_q (by decide)).trans
    ⟨fun ⟨x, e, h⟩ => by obtain ⟨y, k', k⟩ := (mb1 z p p' s J J' x).mp h; exact ⟨y, k', by rw [e, k]⟩, fun ⟨y, h, h'⟩ => ⟨_, h', (mb1 z p p' s J J' _).mpr ⟨y, h, rfl⟩⟩⟩
  have s2 : ∀ u, Ev z p p' s J J' r k0 u (q' k0 2) ↔ ∃ x : Pow (X × X), s.R x ∧ u = (tg' 2 x, 0) := fun u => (ee_q (by decide)).trans
    ⟨fun ⟨x, e, h⟩ => by obtain ⟨y, k', k⟩ := (mb2 z p p' s J J' x).mp h; exact ⟨y, k', by rw [e, k]⟩, fun ⟨y, h, h'⟩ => ⟨_, h', (mb2 z p p' s J J' _).mpr ⟨y, h, rfl⟩⟩⟩
  have s3 : ∀ u, Ev z p p' s J J' r k0 u (q' k0 3) ↔ ∃ x : Pow (Pow X × Pow X), s.Q x ∧ u = (tg' 3 x, 0) := fun u => (ee_q (by decide)).trans
    ⟨fun ⟨x, e, h⟩ => by obtain ⟨y, k', k⟩ := (mb3 z p p' s J J' x).mp h; exact ⟨y, k', by rw [e, k]⟩, fun ⟨y, h, h'⟩ => ⟨_, h', (mb3 z p p' s J J' _).mpr ⟨y, h, rfl⟩⟩⟩
  have t : ∀ a b c : M, Tri3 (Ev z p p' s J J' r k0) (q' k0 4) (a, 0) (b, 0) (c, 0) ↔ TT (X := X) (ord a (ord b c)) := fun a b c => by
    refine (tri_in (by decide)).trans ⟨?_, fun h => ⟨a, b, c, rfl, rfl, rfl, (mb4 z p p' s J J' _).mpr h⟩⟩
    rintro ⟨a', b', c', e1, e2, e3, h⟩
    rw [fst e1, fst e2, fst e3]; exact (mb4 z p p' s J J' _).mp h
  have dec : ∀ {a b c a' b' c' : M}, ord a (ord b c) = ord a' (ord b' c') → a = a' ∧ b = b' ∧ c = c' := fun h => by
    obtain ⟨h1, h2⟩ := Internal.ord_inj h; exact ⟨h1, Internal.ord_inj h2⟩
  refine ⟨s0, s1, s2, s3, fun x y h => tg'_eq (fst h), fun x y h => tg'_eq (fst h), fun b x => (t _ _ _).trans ?_, fun a x y => (t _ _ _).trans ?_,
    fun q b c => (t _ _ _).trans ?_, fun u => ⟨?_, ?_⟩⟩
  · constructor
    · rintro (⟨b', x', e, h⟩ | ⟨b', x', _, e, h⟩ | ⟨b', x', _, e, h⟩)
      · obtain ⟨e1, e2, _⟩ := dec e; rw [tg'_eq e1, tg'_eq e2]; exact h
      · exact absurd (tg'_inj (dec e).1).1 (by decide)
      · exact absurd (tg'_inj (dec e).1).1 (by decide)
    · exact fun h => .inl ⟨b, x, rfl, h⟩
  · constructor
    · rintro (⟨b', x', e, h⟩ | ⟨b', x', _, e, h⟩ | ⟨b', x', _, e, h⟩)
      · exact absurd (tg'_inj (dec e).1).1 (by decide)
      · obtain ⟨e1, e2, e3⟩ := dec e; rw [tg'_eq e1, tg'_eq e2, tg'_eq e3]; exact h
      · exact absurd (tg'_inj (dec e).1).1 (by decide)
    · exact fun h => .inr (.inl ⟨a, x, y, rfl, h⟩)
  · constructor
    · rintro (⟨b', x', e, h⟩ | ⟨b', x', _, e, h⟩ | ⟨b', x', _, e, h⟩)
      · exact absurd (tg'_inj (dec e).1).1 (by decide)
      · exact absurd (tg'_inj (dec e).1).1 (by decide)
      · obtain ⟨e1, e2, e3⟩ := dec e; rw [tg'_eq e1, tg'_eq e2, tg'_eq e3]; exact h
    · exact fun h => .inr (.inr ⟨q, b, c, rfl, h⟩)
  · rintro ⟨h1, h2⟩
    obtain ⟨x, rfl⟩ := (s0 u).mp h1; obtain ⟨y, _, e⟩ := (s2 _).mp h2
    exact absurd (tg'_inj (fst e)).1 (by decide)
  · rintro ⟨h1, h2⟩
    obtain ⟨x, _, rfl⟩ := (s1 u).mp h1; obtain ⟨y, _, e⟩ := (s3 _).mp h2
    exact absurd (tg'_inj (fst e)).1 (by decide)

variable {z p p' s J J' r}
theorem gp_lev {i : N} (hi : i ≤ r) (u : UU) : Gp (Ev z p p' s J J' r k0) (lev k0 i) u ↔
    ∃ c c', Ps z p p' (nu i) c c' ∧ u = (tg' 4 (c, c'), 0) := by
  constructor
  · rintro ⟨h, n⟩
    obtain ⟨x, rfl, k⟩ := set_or h n
    obtain ⟨⟨c, c'⟩, k', rfl⟩ := (mb6 z p p' s J J' i x).mp k
    exact ⟨c, c', k', rfl⟩
  · rintro ⟨c, c', h, rfl⟩
    refine ⟨ee_x.mpr ((mb6 z p p' s J J' i _).mpr ⟨(c, c'), h, rfl⟩), fun k => ?_⟩
    obtain ⟨j, _, e⟩ := ee_self.mp k; exact xp_no e

variable {P : Pow (Tri × Y)} {R : Pow (Tri × Pow (Y × Y))}
theorem gam_true (g : Internal.Game.Good P R z (nu r)) (h1 : Is J s.points (fam P R p)) (h2 : Is J' s.sets (fam P R p'))
    (h0 : z (nu r, Mc.nil p, Mc.nil p')) : Gam (Ev z p p' s J J' r k0) := by
  have fst : ∀ {a b : M}, ((a, 0) : UU) = (b, 0) → a = b := fun h => (Prod.mk.inj h).1
  refine ⟨q' k0 0, q' k0 1, q' k0 2, q' k0 3, q' k0 4, q' k0 5, ⟨lev k0 r, top_lev, ?_⟩, fun l l' h => ?_, fun l l' l'' h h' => ?_⟩
  · refine (pres z p p' s J J' r k0 _ _).core ⟨_, (gp_lev k0 le_rfl _).mpr ⟨Mc.nil p, Mc.nil p', ⟨h0, rfl, rfl, ?_, ?_, fun a _ => ⟨⟨fun _ => id, fun _ => id⟩, ⟨fun _ => id, fun _ => id⟩⟩⟩, rfl⟩⟩
    · exact ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
    · exact ⟨fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  · obtain ⟨i, hi, rfl, rfl⟩ := rung h
    refine (pres z p p' s J J' r k0 _ _).step (ic := fun c => (tg' 4 c, 0)) g h1 h2 (nu_le hi) (nu_lt (lt_succ.mpr le_rfl))
      (gp_lev k0 hi) (gp_lev k0 ((lt_succ.mpr le_rfl).le.trans hi)) fun c c' u v => (tri_in (by decide)).trans ?_
    constructor
    · rintro ⟨a, b, d, e1, rfl, rfl, h⟩
      rw [← fst e1] at h
      have h := (mb5 z p p' s J J' _).mp h
      rcases h with ⟨c1, x, b', e, hb, m⟩ | ⟨c1, x, b', e, m⟩
      · obtain ⟨k1, k2⟩ := Internal.ord_inj e; obtain ⟨k2, k3⟩ := Internal.ord_inj k2
        obtain rfl := tg'_eq k1; subst k2 k3; exact .inl ⟨x, b', hb, rfl, rfl, m⟩
      · obtain ⟨k1, k2⟩ := Internal.ord_inj e; obtain ⟨k2, k3⟩ := Internal.ord_inj k2
        obtain rfl := tg'_eq k1; subst k2 k3; exact .inr ⟨x, b', rfl, rfl, m⟩
    · rintro (⟨x, b, hb, rfl, rfl, m⟩ | ⟨a, q, rfl, rfl, m⟩)
      · exact ⟨_, _, _, rfl, rfl, rfl, (mb5 z p p' s J J' _).mpr (.inl ⟨(c, c'), x, b, rfl, hb, m⟩)⟩
      · exact ⟨_, _, _, rfl, rfl, rfl, (mb5 z p p' s J J' _).mpr (.inr ⟨(c, c'), a, q, rfl, m⟩)⟩
  · obtain ⟨i, _, rfl, rfl⟩ := rung h
    obtain ⟨j, _, rfl, e⟩ := rung h'
    rw [add_right_cancel (lev_inj e)]
end

theorem six_of_model (k0 : M) : Con Fml0 fun a => a = code six := by
  refine six_of_stages fun r => ?_
  obtain ⟨F, t, ht⟩ := tower (mb (mb (C r r)))
  obtain ⟨Y, _, P, R, h⟩ := Internal.Uniform.lemma7 _ F t ht
  obtain ⟨z, g⟩ := good_ex P R (nu r)
  obtain ⟨a, b, c, d, h1, h2, h3, h4, h0⟩ := pick P R rfl (nu 0, nu 0, nu 0) g
  obtain ⟨X, _, s, i1, i2⟩ := h _ _ _ _ (nu_lt h1) (nu_lt h2) (nu_lt h3) (nu_le h4)
  obtain ⟨J, i1⟩ := is_of i1; obtain ⟨J', i2⟩ := is_of i2
  exact ⟨UU, _, (k0, 0), _, HH r k0, dEE (dMb z _ _ s J J'), Mc.ht, gam_true k0 g i1 i2 h0, fun x hx => top hx⟩
end PAProof.Mc

namespace PAProof
open ExactMac
variable [G : Gnd]
/-- In every model of PA: if Mac is consistent, so are the six axioms. -/
theorem six_of_mac (c : Con Fml0 AxMac) : Con Fml0 fun a => a = code six := by
  obtain ⟨K, _, k0, E, D, t, ht⟩ := complete cFo dMac (fun a ha => by
    rcases axMac_iff.mp ha with ⟨σ, _, rfl⟩ | ⟨b, t, rfl, h⟩
    · exact fo_code σ
    · exact fo_ex (fo_all (fo_iff (fo_at _ _) (fo_imp (fo_imp (fo_at _ _) (fo_imp h.fo fo_bot)) fo_bot)))) c
  letI : Internal.Gnd := ⟨K, E, mac_model t ht⟩
  letI : Cd (Internal.Gnd.M) := ‹Cd K›
  haveI : Mc.DE := ⟨t.dE cFo⟩
  exact Mc.six_of_model k0
/-- In every model of PA: Mac is consistent exactly when NF is. -/
theorem mac_iff_nf : Con Fml0 AxMac ↔ Con Fml0 AxNF := ⟨fun h => nf_of_six (six_of_mac h), mac_of_nf⟩
end PAProof
