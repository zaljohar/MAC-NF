import ExactMac.Internal.Extend

/-! The two directions alternate along the internal numbers. The union of
the stages is the required isomorphism. -/

namespace ExactMac.Internal
variable [G : Gnd] {n : ℕ} {Γ : Graph n}
namespace Graph

theorem Shades.nbr {R : Col n → Col n → Prop} (hR : Γ.Shades R) {X : Type} [Int X]
    {f : X → Γ.W} (h : Df f) : Dp fun x => ∃ d, R (Γ.col (f x)) d := by have := hR.d; df

theorem dinv {R : Col n → Col n → Prop} (hR : Γ.Shades R) (T : Pow (Γ.W × Γ.W)) {X : Type} [Int X]
    {m : X → N} {P : X → Pow (Γ.W × Γ.W)} (hm : Df m) (hP : Df P) :
    Dp fun x => Γ.Inv R T (m x) (P x) := by
  have d := hR.d
  have h : Dp fun x => ((∀ a b, P x (a, b) → R (Γ.col a) (Γ.col b)) ∧
      (∀ a b c d, P x (a, b) → P x (c, d) → (a = c ↔ b = d)) ∧
      ∀ a b c d, P x (a, b) → P x (c, d) → (Γ.edge a c ↔ Γ.edge b d)) ∧
      (∀ p, T p → P x p) ∧
      (∀ a b, P x (a, b) → LT (Γ.birth a) (m x) ∧ LT (Γ.birth b) (m x)) ∧
      (∀ a b k w, P x (a, b) → Γ.nb a (k, w) → (∃ d, R (Γ.col w) d) →
        (∃ y', P x (w, y')) ∨ ∃ z, T (a, z)) ∧
      ∀ a b k w, P x (a, b) → Γ.nb b (k, w) → (∃ d, R d (Γ.col w)) →
        (∃ x', P x (x', w)) ∨ ∃ z, T (z, b) := by df
  refine h.congr fun x => ⟨fun h => ⟨⟨fun a b => h.mt.colors, fun a b c d => h.mt.one,
    fun a b c d => h.mt.adj⟩, h.seed, h.bd, h.cl, h.cr⟩, fun ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨⟨fun {a b} => h1.1 a b, fun {a b c d} => h1.2.1 a b c d, fun {a b c d} => h1.2.2 a b c d⟩,
      h2, h3, h4, h5⟩⟩

theorem dcov {R : Col n → Col n → Prop} (hR : Γ.Shades R) {X : Type} [Int X]
    {m : X → N} {P : X → Pow (Γ.W × Γ.W)} (hm : Df m) (hP : Df P) :
    Dp fun x => Γ.Cov R (m x) (P x) := by have d := hR.d; unfold Cov; df

theorem dadv {R : Col n → Col n → Prop} (hR : Γ.Shades R) (σ : Pow (N × (Γ.W × Γ.W)))
    {X : Type} [Int X] {k m : X → N} {P : X → Pow (Γ.W × Γ.W)} (hk : Df k) (hm : Df m)
    (hP : Df P) : Df fun x => Γ.adv R hR σ (k x) (m x) (P x) := by
  have d := hR.d; unfold adv; df

@[dfn] theorem dtr {X : Type} [Int X] {P : X → Pow (Γ.W × Γ.W)} (hP : Df P) :
    Df fun x => Γ.tr (P x) := by unfold tr; df

/-- A finite partial isomorphism extends to every selected vertex on both sides. -/
theorem lift {R : Col n → Col n → Prop} (hR : Γ.Shades R) {T : Pow (Γ.W × Γ.W)} (hT : Finite T)
    (mT : Γ.Match R T) : ∃ U : Pow (Γ.W × Γ.W), Γ.Match R U ∧ (∀ p, T p → U p) ∧
      (∀ x, (∃ d, R (Γ.col x) d) → ∃ y, U (x, y)) ∧ ∀ y, (∃ d, R d (Γ.col y)) → ∃ x, U (x, y) := by
  obtain ⟨σ, hσ⟩ := hT.numbers
  let σ' : Pow (N × (Γ.W × Γ.W)) := ⟨fun p => σ (p.1, (p.2.2, p.2.1)), by df⟩
  have hσ' : Numbers (Γ.tr T) σ' := by
    refine ⟨fun i a b h k => ?_, fun a => hσ.2.1 (a.2, a.1), fun i j a h k => hσ.2.2 i j _ h k⟩
    have := Prod.mk.inj (hσ.1 _ _ _ h k); exact Prod.ext this.2 this.1
  obtain ⟨m1, h1⟩ := hT.bound (f := fun p => Γ.birth p.1) (by df)
  obtain ⟨m2, h2⟩ := hT.bound (f := fun p => Γ.birth p.2) (by df)
  obtain ⟨m0, l1, l2⟩ : ∃ m, LE m1 m ∧ LE m2 m := by
    rcases LE.total m1 m2 with h | h
    · exact ⟨_, h, .refl _⟩
    · exact ⟨_, .refl _, h.le⟩
  let F : N × N × Pow (Γ.W × Γ.W) → N × N × Pow (Γ.W × Γ.W) := fun s =>
    (S s.1, S (S s.2.1), Γ.tr (Γ.adv _ hR.flip σ' s.1 (S s.2.1) (Γ.tr (Γ.adv R hR σ s.1 s.2.1 s.2.2))))
  have dF : Df F := by
    have a : Df fun s : N × N × Pow (Γ.W × Γ.W) => Γ.adv R hR σ s.1 s.2.1 s.2.2 :=
      dadv hR σ (by df) (by df) (by df)
    have b : Df fun s : N × N × Pow (Γ.W × Γ.W) => Γ.adv _ hR.flip σ' s.1 (S s.2.1)
      (Γ.tr (Γ.adv R hR σ s.1 s.2.1 s.2.2)) := dadv hR.flip σ' (by df) (by df) (dtr a)
    dsimp only [F]
    exact (by df : Df fun s : N × N × Pow (Γ.W × Γ.W) => S s.1).pair
      ((by df : Df fun s : N × N × Pow (Γ.W × Γ.W) => S (S s.2.1)).pair (dtr b))
  obtain ⟨g, dg, g0, gs⟩ := iterate (zero, m0, T) dF
  let J : N → Prop := fun k => (g k).1 = k ∧ LE k (g k).2.1 ∧ Γ.Inv R T (g k).2.1 (g k).2.2 ∧
    Γ.Cov R k (g k).2.2 ∧ Γ.Cov (fun a b => R b a) k (Γ.tr (g k).2.2)
  have dJ : Dp J := by
    have a : Dp fun k => Γ.Inv R T (g k).2.1 (g k).2.2 := dinv hR T (by df) (by df)
    have b : Dp fun k => Γ.Cov R k (g k).2.2 := dcov hR (by df) (by df)
    have c : Dp fun k => Γ.Cov (fun a b => R b a) k (Γ.tr (g k).2.2) := dcov hR.flip (by df) (by df)
    exact (by df : Dp fun k => (g k).1 = k).and ((by df : Dp fun k => LE k (g k).2.1).and
      (a.and (b.and c)))
  have step : ∀ k, J k → J (S k) ∧ ∀ p, (g k).2.2 p → (g (S k)).2.2 p := by
    rintro k ⟨e, l, I, c1, c2⟩
    have A := adv_inv hR hσ I l c1
    have cc : Γ.Cov (fun a b => R b a) k (Γ.tr (Γ.adv R hR σ k (g k).2.1 (g k).2.2)) :=
      fun x h s => (c2 x h s).imp fun z h => A.2.2 _ h
    have B := adv_inv hR.flip hσ' A.1.flip l.succ cc
    have eq : g (S k) = (S k, S (S (g k).2.1), Γ.tr (Γ.adv _ hR.flip σ' k (S (g k).2.1)
        (Γ.tr (Γ.adv R hR σ k (g k).2.1 (g k).2.2)))) := by rw [gs]; dsimp only [F]; rw [e]
    dsimp only [J]
    rw [eq]
    refine ⟨⟨rfl, l.S'.succ, B.1.flip, ?_, B.2.1⟩, fun p h => ?_⟩
    · exact fun x h s => (A.2.1 x h s).imp fun z h => B.2.2 (z, x) h
    · exact B.2.2 (p.2, p.1) (A.2.2 p h)
  have all : ∀ k, J k := by
    refine ind dJ ?_ fun k h => (step k h).1
    dsimp only [J]
    rw [g0]
    refine ⟨rfl, zero_le _, ⟨mT, fun _ h => h, fun x y h => ⟨(h1 _ h).trans l1, (h2 _ h).trans l2⟩,
      fun x y k w h _ _ => .inr ⟨y, h⟩, fun x y k w h _ _ => .inr ⟨x, h⟩⟩, ?_, ?_⟩ <;>
    · intro x h
      obtain ⟨c, e, _⟩ := LE.pred h; exact absurd e.symm (S_ne c)
  have mono : ∀ i j, LE i j → ∀ p, (g i).2.2 p → (g j).2.2 p := by
    intro i j h
    exact h ⟨fun j => ∀ p, (g i).2.2 p → (g j).2.2 p, by df⟩
      (fun j h p k => (step j (all j)).2 p (h p k)) fun _ h => h
  have join : ∀ p q, (∃ i, (g i).2.2 p) → (∃ i, (g i).2.2 q) → ∃ i, (g i).2.2 p ∧ (g i).2.2 q := by
    rintro p q ⟨i, h⟩ ⟨j, k⟩
    rcases LE.total i j with l | l
    · exact ⟨j, mono i j l p h, k⟩
    · exact ⟨i, h, mono j i l.le q k⟩
  refine ⟨⟨fun p => ∃ i, (g i).2.2 p, by df⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro x y ⟨i, h⟩; exact (all i).2.2.1.mt.colors h
  · intro x y z w h k
    obtain ⟨i, h, k⟩ := join _ _ h k; exact (all i).2.2.1.mt.one h k
  · intro x y z w h k
    obtain ⟨i, h, k⟩ := join _ _ h k; exact (all i).2.2.1.mt.adj h k
  · exact fun p h => ⟨zero, (all zero).2.2.1.seed p h⟩
  · intro x h
    obtain ⟨y, h⟩ := (all (S (Γ.birth x))).2.2.2.1 x (.refl _) h
    exact ⟨y, _, h⟩
  · intro x h
    obtain ⟨y, h⟩ := (all (S (Γ.birth x))).2.2.2.2 x (.refl _) h
    exact ⟨y, _, h⟩

/-! ## Internal automorphisms -/

variable (Γ) in
def IsAut (g : Pow (Γ.W × Γ.W)) : Prop :=
  (∀ x, ∃ y, g (x, y)) ∧ (∀ y, ∃ x, g (x, y)) ∧
  (∀ x y z w, g (x, y) → g (z, w) → (x = z ↔ y = w)) ∧
  (∀ x y, g (x, y) → Γ.col x = Γ.col y) ∧
  ∀ x y z w, g (x, y) → g (z, w) → (Γ.edge x z ↔ Γ.edge y w)
theorem daut : Dp (Γ.IsAut) := by unfold IsAut; df
variable (Γ) in
def Aut : Type := {g // Γ.IsAut g}
noncomputable instance : Int Γ.Aut := Int.sub daut
theorem daval : Df fun g : Γ.Aut => g.1 := Df.val (h := daut) (f := fun g : Γ.Aut => g) (Df.id' (A := Γ.Aut))

noncomputable def Aut.f (g : Γ.Aut) (x : Γ.W) : Γ.W := Classical.choose (g.2.1 x)
theorem Aut.spec (g : Γ.Aut) (x : Γ.W) : g.1 (x, g.f x) := Classical.choose_spec (g.2.1 x)
theorem Aut.iff (g : Γ.Aut) (x y : Γ.W) : g.f x = y ↔ g.1 (x, y) :=
  ⟨fun h => h ▸ g.spec x, fun h => (g.2.2.2.1 _ _ _ _ (g.spec x) h).mp rfl⟩
@[dfn] theorem Df.aut {X : Type} [Int X] {g : X → Γ.Aut} {f : X → Γ.W} (hg : Df g) (hf : Df f) :
    Df fun x => (g x).f (f x) := by
  have := daval (Γ := Γ)
  exact Df.of_graph (R := fun x y => (g x).1 (f x, y)) (by
    have h : Df fun x => (g x).1 := Df.comp1 (P := fun g : Γ.Aut => g.1) this hg
    df) fun x y => Aut.iff _ _ _
theorem Aut.inj (g : Γ.Aut) {x y : Γ.W} (h : g.f x = g.f y) : x = y :=
  (g.2.2.2.1 _ _ _ _ (g.spec x) (g.spec y)).mpr h
theorem Aut.col (g : Γ.Aut) (x : Γ.W) : Γ.col (g.f x) = Γ.col x := (g.2.2.2.2.1 _ _ (g.spec x)).symm
theorem Aut.edge (g : Γ.Aut) (x y : Γ.W) : Γ.edge (g.f x) (g.f y) ↔ Γ.edge x y :=
  (g.2.2.2.2.2 _ _ _ _ (g.spec x) (g.spec y)).symm

theorem Aut.of {f k : Γ.W → Γ.W} (hf : Df f) (l : ∀ x, k (f x) = x) (r : ∀ x, f (k x) = x)
    (c : ∀ x, Γ.col (f x) = Γ.col x) (e : ∀ x y, Γ.edge (f x) (f y) ↔ Γ.edge x y) :
    ∃ g : Γ.Aut, ∀ x, g.f x = f x := by
  refine ⟨⟨⟨fun p => f p.1 = p.2, hf⟩, fun x => ⟨_, rfl⟩, fun y => ⟨k y, r y⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro x y z w h k
    obtain rfl : f x = y := h
    obtain rfl : f z = w := k
    exact ⟨congrArg f, fun h => by rw [← l x, h, l]⟩
  · intro x y h
    obtain rfl : f x = y := h
    exact (c x).symm
  · intro x y z w h k
    obtain rfl : f x = y := h
    obtain rfl : f z = w := k
    exact (e x z).symm
  · exact fun x => (Aut.iff _ _ _).mpr rfl

noncomputable def Aut.b (g : Γ.Aut) (y : Γ.W) : Γ.W := Classical.choose (g.2.2.1 y)
theorem Aut.right (g : Γ.Aut) (y : Γ.W) : g.f (g.b y) = y :=
  (g.iff _ _).mpr (Classical.choose_spec (g.2.2.1 y))
theorem Aut.left (g : Γ.Aut) (y : Γ.W) : g.b (g.f y) = y := g.inj (g.right _)
theorem Aut.inv (g : Γ.Aut) : ∃ k : Γ.Aut, (∀ x, k.f (g.f x) = x) ∧ ∀ x, g.f (k.f x) = x := by
  have : Df g.b := Df.of_graph (R := fun y x => g.f x = y) (by df)
    fun y x => ⟨fun h => h ▸ g.right y, fun h => h ▸ g.left x⟩
  obtain ⟨k, hk⟩ := Aut.of this (k := g.f) g.right g.left
    (fun x => by rw [← g.col, g.right]) fun x y => by rw [← g.edge, g.right, g.right]
  exact ⟨k, fun x => (hk _).trans (g.left x), fun x => by rw [hk, g.right]⟩
theorem Aut.mul (g h : Γ.Aut) : ∃ k : Γ.Aut, ∀ x, k.f x = g.f (h.f x) :=
  Aut.of (by df) (k := fun x => h.b (g.b x)) (fun x => by rw [g.left, h.left])
    (fun x => by rw [h.right, g.right]) (fun x => (g.col _).trans (h.col x))
    fun x y => (g.edge _ _).trans (h.edge x y)

variable (Γ) in
theorem same_shades : Γ.Shades fun a b => a = b ∧ Γ.ok a where
  d := by df
  okl h := h.2
  okr h := h.1 ▸ h.2
  uniq h k := h.1.symm.trans k.1
  inj h k := h.1.trans k.1.symm
  fit h k := by rw [h.1, k.1]

/-- Finite partial isomorphisms extend to automorphisms. -/
theorem homogeneous {T : Pow (Γ.W × Γ.W)} (hT : Finite T)
    (c : ∀ x y, T (x, y) → Γ.col x = Γ.col y)
    (o : ∀ x y z w, T (x, y) → T (z, w) → (x = z ↔ y = w))
    (e : ∀ x y z w, T (x, y) → T (z, w) → (Γ.edge x z ↔ Γ.edge y w)) :
    ∃ g : Γ.Aut, ∀ x y, T (x, y) → g.f x = y := by
  obtain ⟨U, h1, h2, h3, h4⟩ := lift Γ.same_shades hT
    ⟨fun h => ⟨c _ _ h, Γ.col_ok _⟩, fun h k => o _ _ _ _ h k, fun h k => e _ _ _ _ h k⟩
  exact ⟨⟨U, fun x => h3 x ⟨_, rfl, Γ.col_ok x⟩, fun y => h4 y ⟨_, rfl, Γ.col_ok y⟩,
    fun x y z w => h1.one, fun x y h => (h1.colors h).1, fun x y z w => h1.adj⟩,
    fun x y h => (Aut.iff _ _ _).mpr (h2 _ h)⟩
end Graph
end ExactMac.Internal
