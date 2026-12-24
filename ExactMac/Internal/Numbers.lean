import ExactMac.Internal.Tactic

/-!
# Numbers and finite sets inside the model

The numbers are the least inductive set of the model. They may be
nonstandard. Induction holds for internal predicates only. Finiteness of an
internal set is the internal notion, defined by induction on insertions.
-/

namespace ExactMac.Internal
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
  StrictHomogeneity.CoherentTagged
variable [G : Gnd]

section numbers

private noncomputable def I0 : M := Classical.choose G.h.infinity
private theorem I0_spec : (∃ e, (∀ x, ¬ E x e) ∧ E e I0) ∧
    ∀ x, E x I0 → ∃ y, E y I0 ∧ Successor E x y := Classical.choose_spec G.h.infinity

private def IT : Type := {m : M // E m I0}
private noncomputable instance : Int IT where
  el := Subtype.val
  inj := Subtype.ext
  set := I0
  mem m := ⟨fun h => ⟨⟨m, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩

private noncomputable def z0 : IT := ⟨Classical.choose I0_spec.1, (Classical.choose_spec I0_spec.1).2⟩
private theorem z0_empty (x : M) : ¬ E x z0.1 := (Classical.choose_spec I0_spec.1).1 x
private noncomputable def s0 (a : IT) : IT :=
  ⟨Classical.choose (I0_spec.2 a.1 a.2), (Classical.choose_spec (I0_spec.2 a.1 a.2)).1⟩
private theorem s0_spec (a : IT) : ∀ z, E z (s0 a).1 ↔ E z a.1 ∨ z = a.1 :=
  (Classical.choose_spec (I0_spec.2 a.1 a.2)).2

private theorem s0_ne (a : IT) : s0 a ≠ z0 := fun h =>
  z0_empty a.1 (h ▸ (s0_spec a a.1).mpr (.inr rfl))

private theorem s0_inj {a b : IT} (h : s0 a = s0 b) : a = b := by
  by_contra n
  have h1 : E a.1 b.1 := ((s0_spec b _).mp (h ▸ (s0_spec a a.1).mpr (.inr rfl))).resolve_right
    fun e => n (Subtype.ext e)
  have h2 : E b.1 a.1 := ((s0_spec a _).mp (h ▸ (s0_spec b b.1).mpr (.inr rfl))).resolve_right
    fun e => n (Subtype.ext e.symm)
  obtain ⟨y, hy, k⟩ := G.h.foundation (pair G.h.pair a.1 b.1)
    ⟨a.1, (pair_mem G.h.pair _ _ _).mpr (.inl rfl)⟩
  rcases (pair_mem G.h.pair _ _ _).mp hy with rfl | rfl
  · exact k _ h2 ((pair_mem G.h.pair _ _ _).mpr (.inr rfl))
  · exact k _ h1 ((pair_mem G.h.pair _ _ _).mpr (.inl rfl))

private theorem Df.s0 : Df (s0 : IT → IT) := by
  refine .of (fun m => ∃ a, E a I0 ∧ ∃ b, E b I0 ∧ ord a b = m ∧ E a b ∧
      (∀ z, E z b → E z a ∨ z = a) ∧ ∀ z, E z a → E z b)
    (bdef_congr (bdef_ex (.constant I0) (bdef_ex (.constant I0)
      (bdef_and (bord (.var 1) (.var 2) (.var 0)) (bdef_and (bdef_mem (.var 1) (.var 2))
        (bdef_and (bdef_all (.var 2) (bdef_or (bdef_mem (.var 3) (.var 1))
          (bdef_eq (.var 3) (.var 1)))) (bdef_all (.var 1) (bdef_mem (.var 3) (.var 2))))))))
      fun v => Iff.rfl) ?_
  rintro ⟨a, b⟩
  constructor
  · intro e
    obtain rfl : Internal.s0 a = b := e
    exact ⟨_, a.2, _, (Internal.s0 a).2, rfl, (s0_spec a _).mpr (.inr rfl), fun z => (s0_spec a z).mp,
      fun z h => (s0_spec a z).mpr (.inl h)⟩
  · rintro ⟨x, hx, y, hy, e, h1, h2, h3⟩
    have e := ord_inj (show ord x y = ord a.1 b.1 from e)
    obtain ⟨rfl, rfl⟩ := e
    refine Subtype.ext (G.h.ext _ _ fun z => (s0_spec a z).trans ⟨?_, h2 z⟩)
    rintro (h | rfl)
    · exact h3 z h
    · exact h1

private def Num (a : IT) : Prop := ∀ J : Pow IT, J z0 → (∀ x, J x → J (s0 x)) → J a
private theorem Dp.num : Dp Num := by unfold Num; df [Df.s0]

/-- The numbers of the model. -/
def N : Type := {a : IT // Num a}
noncomputable instance : Int N := Int.sub Dp.num
noncomputable def zero : N := ⟨z0, fun _ h _ => h⟩
noncomputable def S (n : N) : N := ⟨s0 n.1, fun J h k => k _ (n.2 J h k)⟩

theorem Df.S0 : Df S := by
  have v : Df fun n : N => n.1 := Df.val (h := Dp.num) (f := fun n : N => n) (Df.id' (A := N))
  exact Df.into (h := Dp.num) (Df.comp Df.s0 v)
theorem S_ne (n : N) : S n ≠ zero := fun h => s0_ne _ (congrArg Subtype.val h)
theorem S_inj {a b : N} (h : S a = S b) : a = b := Subtype.ext (s0_inj (congrArg Subtype.val h))

theorem ind {P : N → Prop} (d : Dp P) (h0 : P zero) (hs : ∀ n, P n → P (S n)) (n : N) : P n := by
  have k : Dp fun a : IT => ∃ n : N, n.1 = a ∧ P n := by
    have v : Df fun n : N => n.1 := Df.val (h := Dp.num) (f := fun n : N => n) (Df.id' (A := N))
    df [d, v]
  obtain ⟨m, e, h⟩ := n.2 ⟨_, k⟩ ⟨zero, rfl, h0⟩ (by rintro _ ⟨m, rfl, h⟩; exact ⟨S m, rfl, hs m h⟩)
  exact Subtype.ext e ▸ h
end numbers

section
variable {A B X : Type} [Int A] [Int B] [Int X]

theorem Df.S {f : X → N} (h : Df f) : Df fun x => S (f x) := Df.S0.comp h
attribute [dfn] Df.S

theorem num_cases (n : N) : n = zero ∨ ∃ m, n = S m := by
  refine ind (P := fun n => n = zero ∨ ∃ m, n = S m) (by df) (.inl rfl) (fun n _ => .inr ⟨n, rfl⟩) n

/-- Iteration of an internal function. -/
theorem iterate (b : B) {f : B → B} (hf : Df f) :
    ∃ g : N → B, Df g ∧ g zero = b ∧ ∀ n, g (S n) = f (g n) := by
  let R : N → B → Prop := fun n c => ∀ Q : Pow (N × B), Q (zero, b) →
    (∀ m d, Q (m, d) → Q (S m, f d)) → Q (n, c)
  have dR : Dp fun p : N × B => R p.1 p.2 := by dsimp only [R]; df [hf]
  have r0 : R zero b := fun Q h _ => h
  have rs : ∀ n c, R n c → R (S n) (f c) := fun n c h Q h0 h1 => h1 _ _ (h Q h0 h1)
  have inv : ∀ n c, R n c → (n = zero ∧ c = b) ∨ ∃ m d, n = S m ∧ c = f d ∧ R m d := by
    intro n c h
    have k : Dp fun p : N × B => (p.1 = zero ∧ p.2 = b) ∨
      ∃ m d, p.1 = S m ∧ p.2 = f d ∧ R m d := by df [hf]
    refine h ⟨_, k⟩ (.inl ⟨rfl, rfl⟩) ?_
    rintro m d (⟨rfl, rfl⟩ | ⟨m, d, rfl, rfl, h⟩)
    · exact .inr ⟨_, _, rfl, rfl, r0⟩
    · exact .inr ⟨_, _, rfl, rfl, rs _ _ h⟩
  have u : ∀ n, ∃ c, ∀ d, R n d ↔ d = c := by
    refine ind (by df [dR]) ⟨b, fun d => ⟨fun h => ?_, fun h => h ▸ r0⟩⟩ ?_
    · rcases inv _ _ h with h | ⟨m, _, h, _⟩
      · exact h.2
      · exact absurd h.symm (S_ne m)
    · rintro n ⟨c, h⟩
      refine ⟨f c, fun d => ⟨fun k => ?_, fun k => k ▸ rs _ _ ((h c).mpr rfl)⟩⟩
      rcases inv _ _ k with k | ⟨m, e, h1, h2, h3⟩
      · exact absurd k.1 (S_ne n)
      · obtain rfl := S_inj h1
        rw [h2, (h e).mp h3]
  choose g hg using u
  have ge : ∀ n c, g n = c ↔ R n c := fun n c => eq_comm.trans (hg n c).symm
  exact ⟨g, Df.of_graph dR ge, (ge _ _).mpr r0, fun n => (ge _ _).mpr (rs _ _ ((ge _ _).mp rfl))⟩

/-! ## Order -/

def LE (a b : N) : Prop := ∀ Q : Pow N, (∀ x, Q x → Q (S x)) → Q a → Q b
def LT (a b : N) : Prop := LE (S a) b
theorem Dp.le {f g : X → N} (hf : Df f) (hg : Df g) : Dp fun x => LE (f x) (g x) :=
  Dp.comp (P := fun p : N × N => LE p.1 p.2) (by unfold LE; df) (hf.pair hg)
theorem Dp.lt {f g : X → N} (hf : Df f) (hg : Df g) : Dp fun x => LT (f x) (g x) := .le hf.S hg
attribute [dfn] Dp.lt
attribute [dfn] Dp.le

theorem LE.refl (a : N) : LE a a := fun _ _ h => h
theorem LE.trans {a b c : N} (h : LE a b) (k : LE b c) : LE a c := fun Q s q => k Q s (h Q s q)
theorem LE.step (a : N) : LE a (S a) := fun _ s q => s _ q
theorem LE.succ {a b : N} (h : LE a b) : LE a (S b) := h.trans (.step b)
theorem zero_le (a : N) : LE zero a := ind (by df) (.refl _) (fun _ => .succ) a
theorem LE.cases {a b : N} (h : LE a b) : b = a ∨ ∃ c, b = S c ∧ LE a c := by
  refine h ⟨fun b => b = a ∨ ∃ c, b = S c ∧ LE a c, by df⟩ ?_ (.inl rfl)
  rintro x (rfl | ⟨c, rfl, k⟩)
  · exact .inr ⟨x, rfl, .refl _⟩
  · exact .inr ⟨_, rfl, k.succ⟩
theorem LE.pred {a b : N} (h : LE (S a) b) : ∃ c, b = S c ∧ LE a c := by
  rcases h.cases with rfl | ⟨c, rfl, k⟩
  · exact ⟨a, rfl, .refl _⟩
  · exact ⟨c, rfl, (LE.step a).trans k⟩
theorem LE.S' {a b : N} (h : LE a b) : LE (S a) (S b) := fun Q s q =>
  h ⟨fun x => Q (S x), by df⟩ (fun x h => s _ h) q
theorem LT.of_S {a b : N} (h : LT a (S b)) : LE a b := by
  obtain ⟨c, e, k⟩ := LE.pred h; exact S_inj e ▸ k
theorem LT.le {a b : N} (h : LT a b) : LE a b := (LE.step a).trans h
theorem LT.irrefl (a : N) : ¬ LT a a := by
  refine ind (P := fun a => ¬ LT a a) (by df) ?_ (fun a h k => h k.of_S) a
  intro h; obtain ⟨c, e, _⟩ := LE.pred h; exact S_ne c e.symm
theorem LT.asymm {a b : N} (h : LT a b) (k : LT b a) : False := LT.irrefl a (h.trans k.le)
theorem LE.total (a b : N) : LE a b ∨ LT b a := by
  refine ind (P := fun a => LE a b ∨ LT b a) (by df) (.inl (zero_le b)) ?_ a
  rintro a (h | h)
  · rcases h.cases with rfl | ⟨c, rfl, k⟩
    · exact .inr (.refl _)
    · exact .inl k.S'
  · exact .inr h.succ

/-- Standard numerals. -/
noncomputable def num : ℕ → N
  | 0 => zero
  | n+1 => S (num n)
theorem num_inj : ∀ {i j}, num i = num j → i = j
  | 0, 0, _ => rfl
  | 0, _+1, h => absurd h.symm (S_ne _)
  | _+1, 0, h => absurd h (S_ne _)
  | _+1, _+1, h => congrArg Nat.succ (num_inj (S_inj h))

/-! ## Finite sets -/

namespace Pow
def em : Pow A := ⟨fun _ => False, .const _⟩
def ins (x : A) (s : Pow A) : Pow A := ⟨fun a => a = x ∨ s a, by df⟩
def un (s t : Pow A) : Pow A := ⟨fun a => s a ∨ t a, by df⟩
def del (s : Pow A) (x : A) : Pow A := ⟨fun a => s a ∧ a ≠ x, by df⟩
def map (f : A → B) (hf : Df f) (s : Pow A) : Pow B := ⟨fun b => ∃ a, s a ∧ f a = b, by df [hf]⟩
end Pow

theorem Df.ins {f : X → A} {s : X → Pow A} (hf : Df f) (hs : Df s) :
    Df fun x => Pow.ins (f x) (s x) :=
  Df.comp (g := fun p : A × Pow A => Pow.ins p.1 p.2) (by unfold Pow.ins; df) (hf.pair hs)
theorem Df.un {f : X → Pow A} {s : X → Pow A} (hf : Df f) (hs : Df s) :
    Df fun x => Pow.un (f x) (s x) :=
  Df.comp (g := fun p : Pow A × Pow A => Pow.un p.1 p.2) (by unfold Pow.un; df) (hf.pair hs)
theorem Df.del {f : X → A} {s : X → Pow A} (hs : Df s) (hf : Df f) :
    Df fun x => Pow.del (s x) (f x) :=
  Df.comp (g := fun p : Pow A × A => Pow.del p.1 p.2) (by unfold Pow.del; df) (hs.pair hf)
theorem Df.map {f : A → B} {hf : Df f} {s : X → Pow A} (hs : Df s) :
    Df fun x => Pow.map f hf (s x) :=
  Df.comp (g := fun p : Pow A => Pow.map f hf p) (by unfold Pow.map; df [hf]) hs
attribute [dfn] Df.ins
attribute [dfn] Df.un
attribute [dfn] Df.del
attribute [dfn] Df.map

/-- Finiteness as understood by the model. -/
def Finite (s : Pow A) : Prop :=
  ∀ F : Pow (Pow A), F .em → (∀ t x, F t → F (.ins x t)) → F s
theorem Dp.finite {s : X → Pow A} (hs : Df s) : Dp fun x => Finite (s x) :=
  Dp.comp (P := Finite) (by unfold Finite; df) hs
attribute [dfn] Dp.finite

theorem Finite.em : Finite (.em : Pow A) := fun _ h _ => h
theorem Finite.ins {s : Pow A} (h : Finite s) (x : A) : Finite (.ins x s) :=
  fun F a b => b _ _ (h F a b)
theorem Finite.ind {P : Pow A → Prop} (d : Dp P) (h0 : P .em)
    (hs : ∀ t x, Finite t → P t → P (.ins x t)) {s : Pow A} (h : Finite s) : P s :=
  (h ⟨fun s => Finite s ∧ P s, by df [d]⟩ ⟨.em, h0⟩
    fun t x k => ⟨k.1.ins x, hs t x k.1 k.2⟩).2

theorem Finite.sub {s t : Pow A} (h : Finite s) (k : ∀ a, t a → s a) : Finite t := by
  refine h.ind (P := fun s => ∀ t : Pow A, (∀ a, t a → s a) → Finite t) (by df) ?_ ?_ t k
  · intro t k; rw [show t = .em from Pow.ext fun a => ⟨k a, False.elim⟩]; exact .em
  · intro s x _ ih t k
    have h1 := ih (t.del x) fun a h => (k a h.1).resolve_left h.2
    by_cases hx : t x
    · rw [show t = .ins x (t.del x) from Pow.ext fun a => ?_]
      · exact h1.ins x
      · by_cases e : a = x
        · subst e; exact iff_of_true hx (.inl rfl)
        · exact ⟨fun h => .inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩
    · rw [show t = t.del x from Pow.ext fun a => ⟨fun h => ⟨h, fun e => hx (e ▸ h)⟩, fun h => h.1⟩]
      exact h1

theorem Finite.un {s t : Pow A} (h : Finite s) (k : Finite t) : Finite (s.un t) := by
  refine h.ind (P := fun s => Finite (s.un t)) (by df) ?_ ?_
  · exact k.sub fun a h => h.resolve_left id
  · intro s x _ ih; exact (ih.ins x).sub fun a h => by
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)

theorem Finite.map {s : Pow A} (h : Finite s) {f : A → B} (hf : Df f) : Finite (s.map f hf) := by
  refine h.ind (P := fun s => Finite (s.map f hf)) (by df) ?_ ?_
  · exact Finite.em.sub fun b ⟨a, h, _⟩ => h
  · rintro s x _ ih; exact (ih.ins (f x)).sub fun b ⟨a, h, e⟩ => by
      rcases h with rfl | h
      · exact .inl e.symm
      · exact .inr ⟨a, h, e⟩

theorem Finite.one (a : A) : Finite (.ins a .em : Pow A) := Finite.em.ins a

theorem Finite.bound {s : Pow A} (h : Finite s) {f : A → N} (hf : Df f) :
    ∃ m, ∀ a, s a → LT (f a) m := by
  refine h.ind (P := fun s => ∃ m, ∀ a, s a → LT (f a) m) (by df [hf]) ⟨zero, fun _ h => h.elim⟩ ?_
  rintro s x _ ⟨m, hm⟩
  rcases LE.total (S (f x)) m with k | k
  · exact ⟨m, fun a h => h.elim (fun e => e ▸ k) (hm a)⟩
  · exact ⟨S (f x), fun a h => h.elim (fun e => e ▸ .refl _) fun h => (hm a h).trans k.le⟩

/-- An injective numbering of a set, as a set of pairs. -/
def Numbers (s : Pow A) (e : Pow (N × A)) : Prop :=
  (∀ n a b, e (n, a) → e (n, b) → a = b) ∧ (∀ a, s a ↔ ∃ n, e (n, a)) ∧
    ∀ n m a, e (n, a) → e (m, a) → n = m
theorem Dp.numbers {s : X → Pow A} {e : X → Pow (N × A)} (hs : Df s) (he : Df e) :
    Dp fun x => Numbers (s x) (e x) :=
  Dp.comp (P := fun p : Pow A × Pow (N × A) => Numbers p.1 p.2) (by unfold Numbers; df) (hs.pair he)
attribute [dfn] Dp.numbers

theorem Finite.numbers {s : Pow A} (h : Finite s) : ∃ e, Numbers s e := by
  suffices ∃ e, Numbers s e ∧ ∃ m, ∀ n a, e (n, a) → LT n m from this.imp fun _ h => h.1
  refine h.ind (P := fun s => ∃ e, Numbers s e ∧ ∃ m, ∀ n a, e (n, a) → LT n m) (by df) ?_ ?_
  · exact ⟨.em, ⟨fun _ _ _ h => h.elim, fun a => ⟨False.elim, fun ⟨_, h⟩ => h⟩,
      fun _ _ _ h => h.elim⟩, zero, fun _ _ h => h.elim⟩
  · rintro s x _ ⟨e, ⟨h1, h2, h3⟩, m, hm⟩
    by_cases hx : s x
    · rw [show s.ins x = s from Pow.ext fun a => ⟨fun h => h.elim (fun e => e ▸ hx) id, .inr⟩]
      exact ⟨e, ⟨h1, h2, h3⟩, m, hm⟩
    refine ⟨e.ins (m, x), ⟨?_, ?_, ?_⟩, S m, ?_⟩
    · rintro n a b (h | h) (k | k)
      · exact (Prod.mk.inj h).2.trans (Prod.mk.inj k).2.symm
      · exact absurd (hm _ _ k) ((Prod.mk.inj h).1 ▸ LT.irrefl _)
      · exact absurd (hm _ _ h) ((Prod.mk.inj k).1 ▸ LT.irrefl _)
      · exact h1 n a b h k
    · intro a
      constructor
      · rintro (rfl | h)
        · exact ⟨m, .inl rfl⟩
        · obtain ⟨n, h⟩ := (h2 a).mp h; exact ⟨n, .inr h⟩
      · rintro ⟨n, h | h⟩
        · exact .inl (Prod.mk.inj h).2
        · exact .inr ((h2 a).mpr ⟨n, h⟩)
    · rintro n k a (h | h) (l | l)
      · exact (Prod.mk.inj h).1.trans (Prod.mk.inj l).1.symm
      · exact absurd ((h2 a).mpr ⟨_, l⟩) ((Prod.mk.inj h).2 ▸ hx)
      · exact absurd ((h2 a).mpr ⟨_, h⟩) ((Prod.mk.inj l).2 ▸ hx)
      · exact h3 _ _ _ h l
    · rintro n a (h | h)
      · exact (Prod.mk.inj h).1 ▸ LE.refl _
      · exact (hm _ _ h).succ

/-- Finitely many choices need no axiom of choice. -/
theorem Finite.choice {s : Pow A} (h : Finite s) {R : A → B → Prop}
    (hR : Dp fun p : A × B => R p.1 p.2) (t : ∀ a, s a → ∃ b, R a b) :
    ∃ r : Pow (A × B), Finite r ∧ (∀ a, s a → ∃ b, r (a, b)) ∧ ∀ a b, r (a, b) → s a ∧ R a b := by
  refine h.ind (P := fun s => (∀ a, s a → ∃ b, R a b) → ∃ r : Pow (A × B), Finite r ∧
    (∀ a, s a → ∃ b, r (a, b)) ∧ ∀ a b, r (a, b) → s a ∧ R a b) (by df) ?_ ?_ t
  · exact fun _ => ⟨.em, .em, fun _ h => h.elim, fun _ _ h => h.elim⟩
  · rintro s x _ ih t
    obtain ⟨r, h1, h2, h3⟩ := ih fun a h => t a (.inr h)
    obtain ⟨b, hb⟩ := t x (.inl rfl)
    refine ⟨r.ins (x, b), h1.ins _, ?_, ?_⟩
    · rintro a (rfl | h)
      · exact ⟨b, .inl rfl⟩
      · exact (h2 a h).imp fun _ => .inr
    · rintro a c (h | h)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨.inl rfl, hb⟩
      · exact ⟨.inr (h3 _ _ h).1, (h3 _ _ h).2⟩
end
end ExactMac.Internal
