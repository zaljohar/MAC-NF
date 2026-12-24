import PAProof.Ladder
import PAProof.SixNF
import PAProof.Quot
import PAProof.Solution

/-!
# One sentence for the comparison, and a solution from an endless ladder

`Gam E` is a single sentence of the language of set theory. In a definable model
of it with an endless ladder one plays through all elements in the order of
their codes, and reads off a model of the six axioms.
-/

namespace PAProof
open StrictHomogeneity ExactMac.GraphLimit Sentences ShortList
attribute [local irreducible] pr

/-! ## The sentence -/
section
variable {U : Type} (E : U → U → Prop)
/-- w is the ordered pair of x and y. -/
def OPr (w x y : U) : Prop := ∃ a b, Two E a x x ∧ Two E b x y ∧ Two E w a b
def Tri3 (t r x y : U) : Prop := ∃ w, E w t ∧ ∃ v, OPr E w r v ∧ OPr E v x y
def Gp (l p : U) : Prop := E p l ∧ ¬ E p p
/-- The relational structure given by eight elements. -/
@[reducible] def Hm (a0 a1 a2 a3 t m l l' : U) : Rels U where
  S i x := E x (![a0,a1,a2,a3] i)
  G i p := Gp E (if i = 0 then l else l') p
  T := Tri3 E t
  M := Tri3 E m
def Rung (l' l : U) : Prop := E l l ∧ E l' l' ∧ E l' l ∧ l' ≠ l
def CoreH (a0 a1 a2 a3 t m l l' : U) : Prop := (Hm E a0 a1 a2 a3 t m l l').Core
def StepH (a0 a1 a2 a3 t m l l' : U) : Prop := (Hm E a0 a1 a2 a3 t m l l').Step 0
def Gam : Prop := ∃ a0 a1 a2 a3 t m,
  (∃ o, Top E o ∧ CoreH E a0 a1 a2 a3 t m o o) ∧ (∀ l l', Rung E l' l → StepH E a0 a1 a2 a3 t m l l') ∧
  ∀ l l' l'', Rung E l' l → Rung E l'' l → l' = l''
end
theorem rOPr : Rp 3 fun _ E v => OPr E (v 0) (v 1) (v 2) := by unfold OPr; rp [Rp.a3 rTwo]
theorem rTri3 : Rp 4 fun _ E v => Tri3 E (v 0) (v 1) (v 2) (v 3) := by unfold Tri3; rp [Rp.a3 rOPr]
theorem rGp : Rp 2 fun _ E v => Gp E (v 0) (v 1) := by unfold Gp; rp
theorem rRung : Rp 2 fun _ E v => Rung E (v 0) (v 1) := by unfold Rung; rp
theorem rTop : Rp 1 fun _ E v => Top E (v 0) := by unfold Top; rp
/-- The pairs among the points. -/
def Prr {U : Type} (E : U → U → Prop) (a t b x y : U) : Prop := ∀ z, E z a → (Tri3 E t b z z ↔ z = x ∨ z = y)
theorem rPrr : Rp 5 fun _ E v => Prr E (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold Prr; rp [Rp.a4 rTri3]
theorem rCore : Rp 8 fun _ E v => CoreH E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  refine Rp.congr (P := fun M E v =>
    (∀ a, E a (v 1) → ∀ b, E b (v 1) → (∀ x, E x (v 0) → (Tri3 E (v 4) a x x ↔ Tri3 E (v 4) b x x)) → a = b) ∧
    (∀ a, E a (v 1) → ∀ b, E b (v 1) → ∃ c, E c (v 1) ∧ ∀ x, E x (v 0) → (Tri3 E (v 4) c x x ↔ ¬ (Tri3 E (v 4) a x x ∧ Tri3 E (v 4) b x x))) ∧
    (∀ a, E a (v 0) → ∃ c, E c (v 1) ∧ ∀ x, E x (v 0) → (Tri3 E (v 4) c x x ↔ x = a)) ∧
    (∀ r, E r (v 2) → ∃ c, E c (v 1) ∧ ∀ x, E x (v 0) → (Tri3 E (v 4) c x x ↔ Tri3 E (v 4) r x x)) ∧
    (∀ c, E c (v 1) → ∃ r, E r (v 2) ∧ ∀ x, E x (v 0) → (Tri3 E (v 4) r x x ↔ Tri3 E (v 4) c x x)) ∧
    (∀ q, E q (v 3) → ∃ b, E b (v 1) ∧ ∀ x, E x (v 0) → (Tri3 E (v 4) b x x ↔ ∃ c, E c (v 1) ∧ Tri3 E (v 4) q c c ∧ Tri3 E (v 4) c x x)) ∧
    (∀ q, E q (v 3) → ∀ q', E q' (v 3) → ∃ s, E s (v 3) ∧ ∀ c, E c (v 1) → (Tri3 E (v 4) s c c ↔
      ∃ x, E x (v 0) ∧ ∃ y, E y (v 0) ∧ ∃ z, E z (v 0) ∧ ∃ d, E d (v 1) ∧ ∃ e, E e (v 1) ∧
        Prr E (v 0) (v 4) d x y ∧ Prr E (v 0) (v 4) e y z ∧ Prr E (v 0) (v 4) c x z ∧ Tri3 E (v 4) q d d ∧ Tri3 E (v 4) q' e e)) ∧
    (∃ q, E q (v 3) ∧ ∀ b, E b (v 1) → ∀ c, E c (v 1) → (Tri3 E (v 4) q b c ↔ ∃ x, E x (v 0) ∧ Tri3 E (v 4) b x x ∧ Tri3 E (v 4) c x x)) ∧
    (∀ r, E r (v 2) → ∃ q, E q (v 3) ∧ ∀ b, E b (v 1) → (Tri3 E (v 4) q b b ↔ ∃ x, E x (v 0) ∧ ∃ y, E y (v 0) ∧ Prr E (v 0) (v 4) b x y ∧ Tri3 E (v 4) r x y)) ∧
    (∃ p, Gp E (v 6) p) ∧ ∀ x, ¬ (E x (v 0) ∧ E x (v 2)) ∧ ¬ (E x (v 1) ∧ E x (v 3))) ?_ fun M E v => ?_
  · rp [Rp.a4 rTri3, Rp.a5 rPrr, Rp.a2 rGp]
  · exact ⟨fun ⟨a,b,c,d,e,f,g,h,i,j,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k⟩,
      fun ⟨a,b,c,d,e,f,g,h,i,j,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k⟩⟩
theorem rStep : Rp 8 fun _ E v => StepH E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
  refine Rp.congr (P := fun M E v =>
    (∀ p, Gp E (v 6) p → ∀ x y, Tri3 E (v 5) p x y → (E x (v 0) ∧ E y (v 1)) ∨ (E x (v 2) ∧ E y (v 3))) ∧
    (∀ p, Gp E (v 6) p → ∀ x y, Tri3 E (v 5) p x y → ∀ x' y', Tri3 E (v 5) p x' y' → E x (v 0) → E x' (v 0) → (x = x' ↔ y = y')) ∧
    (∀ p, Gp E (v 6) p → ∀ r q, Tri3 E (v 5) p r q → ∀ x y, Tri3 E (v 5) p x y → ∀ x' y', Tri3 E (v 5) p x' y' →
      E r (v 2) → E x (v 0) → E x' (v 0) → (Tri3 E (v 4) r x x' ↔ Tri3 E (v 4) q y y')) ∧
    (∀ p, Gp E (v 6) p → ∀ x, (E x (v 0) ∨ E x (v 2)) → ∃ p' y, Gp E (v 7) p' ∧ Tri3 E (v 5) p' x y ∧ ∀ a b, Tri3 E (v 5) p a b → Tri3 E (v 5) p' a b) ∧
    ∀ p, Gp E (v 6) p → ∀ y, (E y (v 1) ∨ E y (v 3)) → ∃ p' x, Gp E (v 7) p' ∧ Tri3 E (v 5) p' x y ∧ ∀ a b, Tri3 E (v 5) p a b → Tri3 E (v 5) p' a b) ?_ fun M E v => ?_
  · rp [Rp.a4 rTri3, Rp.a2 rGp]
  · exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩, fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩
theorem a8 {n : ℕ} {R : ∀ M : Type, (M → M → Prop) → M → M → M → M → M → M → M → M → Prop}
    (h : Rp 8 fun M E v => R M E (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) (a b c d e f g i : Fin n) :
    Rp n fun M E v => R M E (v a) (v b) (v c) (v d) (v e) (v f) (v g) (v i) := h.rename ![a,b,c,d,e,f,g,i]
theorem rGam : Rp 0 fun _ E _ => Gam E := by
  unfold Gam; rp [a8 rCore, a8 rStep, Rp.a2 rRung, Rp.a1 rTop]
noncomputable def gam : Fml Empty 0 := Classical.choose (sentence rGam)
theorem gam_says : Says gam fun _ E => Gam E := Classical.choose_spec (sentence rGam)

/-! ## Six axioms from a solution -/
theorem six_of_solution {X : Type} (S : ExactMac.Solution X) : Six X fun x y => S.f y x := by
  obtain ⟨b, h, e⟩ := S.six
  have h' : b.mem = fun x y => S.f y x := funext fun x => funext fun y => propext (h x y)
  rw [← h']
  exact ⟨e, fun a c => ⟨_, b.mem_stroke a c⟩, fun a => ⟨_, b.mem_singleton a⟩, fun a => ⟨_, b.mem_sUnion a⟩,
    fun a c => ⟨_, b.mem_ucomp a c⟩, ⟨_, b.mem_interRel⟩⟩

variable [G : Gnd]
section
variable {U : Type} [Cd U] {E : U → U → Prop} (dE : Dp fun p : U × U => E p.1 p.2)
include dE
theorem dTwo : Dp fun p : U × U × U => Two E p.1 p.2.1 p.2.2 := by unfold Two; pdf
theorem dOPr : Dp fun p : U × U × U => OPr E p.1 p.2.1 p.2.2 := by have := dTwo dE; unfold OPr; pdf
theorem dTri3 : Dp fun p : U × U × U × U => Tri3 E p.1 p.2.1 p.2.2.1 p.2.2.2 := by have := dOPr dE; unfold Tri3; pdf

/-- The play through all elements. -/
theorem con_of_endless {H : N → U → Prop} (hH : Ht E H) (hG : Gam E) (hx : ∀ x, Top E x → ∀ s, ¬ H s x) :
    Con Fml0 fun a => a = code six := by
  obtain ⟨a0, a1, a2, a3, t, m, ⟨o, ho, hc⟩, hs, hu⟩ := hG
  replace hs : ∀ l l', Rung E l' l → (Hm E a0 a1 a2 a3 t m l l').Step 0 := hs
  replace hc : (Hm E a0 a1 a2 a3 t m o o).Core := hc
  have dT := dTri3 dE; have dH := hH.d
  have dTt : Dp fun p : U × U × U => Tri3 E t p.1 p.2.1 p.2.2 := dT.comp (f := fun p : U × U × U => (t, p)) (by pdf)
  have dTm : Dp fun p : U × U × U => Tri3 E m p.1 p.2.1 p.2.2 := dT.comp (f := fun p : U × U × U => (m, p)) (by pdf)
  let T := Tri3 E t; let M := Tri3 E m
  -- the ladder
  let J : U → Prop := fun l => E l l ∧ ∀ s, ¬ H s l
  have dJ : Dp J := by dsimp only [J]; pdf
  have dn : ∀ l, ∃ l', J l → Rung E l' l ∧ J l' := by
    intro l
    by_cases hl : J l
    · have h1 := hl.2 (0+1)
      rw [hH.s] at h1; push Not at h1
      obtain ⟨y, k1, k2, k3, _⟩ := h1
      refine ⟨y, fun _ => ⟨⟨hl.1, k2, k1, k3⟩, k2, fun s hs' => hl.2 (s+1) ((hH.s _ _).mpr fun z q1 q2 q3 => ?_)⟩⟩
      rw [hu l z y ⟨hl.1, q2, q1, q3⟩ ⟨hl.1, k2, k1, k3⟩]; exact hs'
    · exact ⟨l, fun h => (hl h).elim⟩
  -- a state: a rung and a position on it
  let Ok : U × U → Prop := fun s => J s.1 ∧ Gp E s.1 s.2
  let Kp : U → U → Prop := fun p p' => ∀ a b, M p a b → M p' a b
  let S0 : Fin 4 → U → Prop := fun i x => E x (![a0,a1,a2,a3] i)
  have nxt : ∀ q : (U × U) × U, ∃ s' : U × U, Ok q.1 → Ok s' ∧ Kp q.1.2 s'.2 ∧
      ((E q.2 a0 ∨ E q.2 a2) → ∃ y, M s'.2 q.2 y) ∧ ((E q.2 a1 ∨ E q.2 a3) → ∃ x, M s'.2 x q.2) := by
    rintro ⟨⟨l, p⟩, u⟩
    by_cases h0 : Ok (l, p)
    · obtain ⟨s1, h1, h2, h3⟩ : ∃ s' : U × U, Ok s' ∧ Kp p s'.2 ∧ ((E u a0 ∨ E u a2) → ∃ y, M s'.2 u y) := by
        by_cases hu : E u a0 ∨ E u a2
        · obtain ⟨l', k⟩ := dn l
          obtain ⟨r, j⟩ := k h0.1
          obtain ⟨p', y, g, mm, k'⟩ := (hs l l' r).forth p h0.2 u hu
          exact ⟨(l', p'), ⟨j, g⟩, k', fun _ => ⟨y, mm⟩⟩
        · exact ⟨(l, p), h0, fun _ _ h => h, fun h => absurd h hu⟩
      by_cases hu : E u a1 ∨ E u a3
      · obtain ⟨l', k⟩ := dn s1.1
        obtain ⟨r, j⟩ := k h1.1
        obtain ⟨p', y, g, mm, k'⟩ := (hs s1.1 l' r).back s1.2 h1.2 u hu
        exact ⟨(l', p'), fun _ => ⟨⟨j, g⟩, fun a b h => k' _ _ (h2 a b h), fun h => (h3 h).imp fun _ h => k' _ _ h,
          fun _ => ⟨y, mm⟩⟩⟩
      · exact ⟨s1, fun _ => ⟨h1, h2, h3, fun h => absurd h hu⟩⟩
    · exact ⟨(l, p), fun h => (h0 h).elim⟩
  obtain ⟨f, df, hf⟩ := skolem (X := (U × U) × U) (A := U × U)
    (R := fun q s' => Ok q.1 → Ok s' ∧ Kp q.1.2 s'.2 ∧
      ((E q.2 a0 ∨ E q.2 a2) → ∃ y, M s'.2 q.2 y) ∧ ((E q.2 a1 ∨ E q.2 a3) → ∃ x, M s'.2 x q.2))
    (by dsimp only [Ok, Kp, J, M, Gp]; pdf) nxt
  obtain ⟨p0, h0⟩ := hc.start
  have d0 := Df.at0 (K := U) o
  obtain ⟨run, drun, r0, r1⟩ := rec_ex (X := N) (A := U × U) (a0 := fun _ => (o, p0))
    (h := fun _ n s => f (s, at0 o n)) (.const _) (by pdf)
  have dr : Df fun n => run 0 n := drun.sep 0
  have ok : ∀ n, Ok (run 0 n) := ind (P := fun n => Ok (run 0 n)) (by dsimp only [Ok, J, Gp]; pdf)
    (by rw [r0]; exact ⟨⟨ho.1, hx o ho⟩, h0⟩) fun n ih => by rw [r1]; exact (hf _ ih).1
  have mono : ∀ i j, i ≤ j → Kp (run 0 i).2 (run 0 j).2 := by
    intro i j
    refine ind (P := fun j => i ≤ j → Kp (run 0 i).2 (run 0 j).2) (by dsimp only [Kp, M]; pdf) ?_ ?_ j
    · intro h; rw [le_antisymm h (zero_le' i)]; exact fun _ _ h => h
    · intro j ih h
      rcases h.lt_or_eq with h | rfl
      · rw [r1]; exact fun a b k => (hf _ (ok j)).2.1 a b (ih (lt_succ.mp h) a b k)
      · exact fun _ _ h => h
  have st : ∀ n, (Hm E a0 a1 a2 a3 t m (run 0 n).1 (Classical.choose (dn (run 0 n).1))).Step 0 := fun n =>
    hs _ _ (Classical.choose_spec (dn (run 0 n).1) (ok n).1).1
  let mm : U → U → Prop := fun x y => ∃ n, M (run 0 n).2 x y
  have dmm : Dp fun p : U × U => mm p.1 p.2 := by dsimp only [mm, M]; pdf
  have l1 : ∀ i j : N, i ≤ i + j := fun i j => le_add_of_nonneg_right (zero_le' j)
  have l2 : ∀ i j : N, j ≤ i + j := fun i j => le_add_of_nonneg_left (zero_le' i)
  obtain ⟨S, hS⟩ := solution_on (H := Hm E a0 a1 a2 a3 t m o o) hc (m := mm)
    (by rintro x y ⟨n, h⟩; exact (st n).sorts _ (ok n).2 _ _ h)
    (by rintro x y x' y' ⟨i, h⟩ ⟨j, h'⟩
        exact (st (i+j)).same _ (ok _).2 _ _ (mono _ _ (l1 i j) _ _ h) _ _ (mono _ _ (l2 i j) _ _ h'))
    (by rintro r q x y x' y' ⟨l, h0⟩ ⟨i, h⟩ ⟨j, h'⟩
        exact (st (l+i+j)).test _ (ok _).2 _ _ (mono _ _ ((l1 l i).trans (l1 _ j)) _ _ h0) _ _
          (mono _ _ ((l2 l i).trans (l1 _ j)) _ _ h) _ _ (mono _ _ (l2 _ j) _ _ h'))
    (by intro x hx
        obtain ⟨y, h⟩ := (hf (run 0 (cd x), at0 o (cd x)) (ok _)).2.2.1 (by rw [at0_el]; exact hx)
        rw [← r1, at0_el] at h; exact ⟨y, _, h⟩)
    (by intro x hx
        obtain ⟨y, h⟩ := (hf (run 0 (cd x), at0 o (cd x)) (ok _)).2.2.2 (by rw [at0_el]; exact hx)
        rw [← r1, at0_el] at h; exact ⟨y, _, h⟩)
  have dS : Dp fun x : U => E x a0 := by pdf
  letI : Cd {x // (Hm E a0 a1 a2 a3 t m o o).S 0 x} := Cd.sub dS
  have dv : Df (Subtype.val : {x // (Hm E a0 a1 a2 a3 t m o o).S 0 x} → U) := Df.val1 dS
  obtain ⟨e⟩ : Nonempty {x // (Hm E a0 a1 a2 a3 t m o o).S 0 x} := by
    obtain ⟨q, _, h⟩ := hc.overlap
    by_contra n
    have no : ∀ x, ¬ E x a0 := fun x h => n ⟨⟨x, h⟩⟩
    obtain ⟨b, hb, k⟩ := hc.union q ‹_›
    -- a subset b exists, so some point is matched with it
    obtain ⟨y, i, h⟩ : ∃ y, mm y b := by
      obtain ⟨y, h⟩ := (hf (run 0 (cd b), at0 o (cd b)) (ok _)).2.2.2 (by rw [at0_el]; exact .inl hb)
      rw [← r1, at0_el] at h; exact ⟨y, _, h⟩
    rcases (st i).sorts _ (ok i).2 _ _ h with h | h
    · exact no _ h.1
    · exact (hc.apart b).2 ⟨hb, h.2⟩
  refine std_con e (E := fun x y => S.f y x) ?_ six ((six_says _ _).mpr (six_of_solution S))
  refine Dp.congr (P := fun p : {x // (Hm E a0 a1 a2 a3 t m o o).S 0 x} × {x // (Hm E a0 a1 a2 a3 t m o o).S 0 x} =>
    ∃ c, E c a1 ∧ mm p.2.1 c ∧ Tri3 E t c p.1.1 p.1.1) (by pdf) fun p => hS _ _
end

/-- It is enough to have a model of Γ with a ladder of height r, for every r. -/
theorem six_of_stages (h : ∀ r : N, ∃ (U : Type) (_ : Cd U) (_ : U) (E : U → U → Prop) (H : N → U → Prop),
      (Dp fun p : U × U => E p.1 p.2) ∧ Ht E H ∧ Gam E ∧ ∀ x, Top E x → ∀ s ≤ r, ¬ H s x) :
    Con Fml0 fun a => a = code six := by
  obtain ⟨U, _, _, E, H, dE, hH, hG, hx⟩ := ladder gam fun r => by
    obtain ⟨U, c, u, E, H, a, b, g, d⟩ := h r
    exact ⟨U, c, u, E, H, a, b, (gam_says _ _).mpr g, d⟩
  exact con_of_endless dE hH ((gam_says _ _).mp hG) hx
end PAProof
