import ExactMac.Typed.Sets

/-!
# The universe of NF is infinite

This is the case of Specker's theorem needed here. Suppose the universe is
finite. Start from the empty set and take power sets as long as the result
still fits into the universe. One level higher the same process makes exactly
one more step. By typical ambiguity its length must have the same parity.
Good sets below record that parity, counted back from the last step.
-/

namespace ExactMac.Typed
variable [G : Gnd]

def Un (A : Type) [Int A] : Pow A := ⟨fun _ => True, Dp.const _⟩

section
variable {A : Type} [Int A]

/-- The power set of a does not fit into A. -/
def Top (a : Pow A) : Prop := ¬ ∃ b : Pow A, Eqv b (pw a)
theorem Dp.top {X : Type} [Int X] {f : X → Pow A} (hf : Df f) : Dp fun x => Top (f x) := by
  unfold Top; dt
attribute [tfn] Dp.top

def Good (Z : Pow (Pow A)) : Prop :=
  (∀ a, Top a → Z a) ∧ ∀ a b : Pow A, Eqv b (pw a) → (Z a ↔ ¬ Z b)

theorem no_growth (h : Finite (Un A)) {D : Pow A → Prop} (d : Dp D)
    (k : ∀ a, D a → ∃ b, D b ∧ Lt a b) (a : Pow A) : ¬ D a := by
  intro ha
  have : ∃ b, D b ∧ Le (Un A) b := by
    refine h.ind (P := fun s => ∃ b, D b ∧ Le s b) (by dt) ⟨a, ha, .of_sub fun _ h => h.elim⟩ ?_
    rintro s x _ ⟨b, hb, l⟩
    obtain ⟨b', hb', l'⟩ := k b hb
    refine ⟨b', hb', ?_⟩
    by_cases hx : s x
    · rw [ins_old hx]; exact (l.trans_lt l').le
    · obtain ⟨r, e, z, hz, m⟩ := l.trans_lt l'
      have := e.extend hx m
      rw [ins_old hz] at this; exact ⟨_, this⟩
  obtain ⟨b, hb, l⟩ := this
  obtain ⟨b', _, l'⟩ := k b hb
  exact h.not_lt ((l.trans_lt l').trans_le (.of_sub fun _ _ => trivial))

theorem grow {a b : Pow A} (h : Eqv b (pw a)) : Lt a b := (cantor a).trans_le h.symm.le

theorem good_unique (h : Finite (Un A)) {Z Z' : Pow (Pow A)} (g : Good Z) (g' : Good Z')
    (a : Pow A) : Z a ↔ Z' a := by
  by_contra n
  refine no_growth h (D := fun a => ¬ (Z a ↔ Z' a)) (by dt) (fun a n => ?_) a n
  by_cases t : Top a
  · exact absurd (iff_of_true (g.1 a t) (g'.1 a t)) n
  · obtain ⟨b, hb⟩ := not_not.mp t
    refine ⟨b, fun e => n ?_, grow hb⟩
    rw [g.2 a b hb, g'.2 a b hb, e]

def Cl (Ze Zo : Pow (Pow A)) : Prop := (∀ a, Top a → Ze a) ∧
  ∀ a b, Eqv b (pw a) → (Ze b → Zo a) ∧ (Zo b → Ze a)
def Ev (a : Pow A) : Prop := ∀ Ze Zo, Cl Ze Zo → Ze a
def Od (a : Pow A) : Prop := ∀ Ze Zo, Cl Ze Zo → Zo a
theorem Dp.ev : Dp (Ev : Pow A → Prop) := by unfold Ev Cl; dt
theorem Dp.od : Dp (Od : Pow A → Prop) := by unfold Od Cl; dt

theorem ev_top {a : Pow A} (h : Top a) : Ev a := fun _ _ c => c.1 a h
theorem od_step {a b : Pow A} (h : Eqv b (pw a)) (k : Ev b) : Od a :=
  fun Ze Zo c => (c.2 a b h).1 (k Ze Zo c)
theorem ev_step {a b : Pow A} (h : Eqv b (pw a)) (k : Od b) : Ev a :=
  fun Ze Zo c => (c.2 a b h).2 (k Ze Zo c)

theorem parity_inv : (∀ a : Pow A, Ev a → Top a ∨ ∃ b : Pow A, Eqv b (pw a) ∧ Od b) ∧
    ∀ a : Pow A, Od a → ∃ b : Pow A, Eqv b (pw a) ∧ Ev b := by
  have d1 := Dp.ev (A := A); have d2 := Dp.od (A := A)
  let Ze : Pow (Pow A) := ⟨fun a => Ev a ∧ (Top a ∨ ∃ b : Pow A, Eqv b (pw a) ∧ Od b), by dt [d1, d2]⟩
  let Zo : Pow (Pow A) := ⟨fun a => Od a ∧ ∃ b : Pow A, Eqv b (pw a) ∧ Ev b, by dt [d1, d2]⟩
  have c : Cl Ze Zo := ⟨fun a t => ⟨ev_top t, .inl t⟩, fun a b h =>
    ⟨fun k => ⟨od_step h k.1, b, h, k.1⟩, fun k => ⟨ev_step h k.1, .inr ⟨b, h, k.1⟩⟩⟩⟩
  exact ⟨fun a h => (h Ze Zo c).2, fun a h => (h Ze Zo c).2⟩

theorem od_eqv {a a' : Pow A} (e : Eqv a a') (h : Od a) : Od a' := by
  obtain ⟨b, h, k⟩ := parity_inv.2 a h; exact od_step (h.trans e.pw) k

theorem good_exists (h : Finite (Un A)) : ∃ Z : Pow (Pow A), Good Z := by
  have d1 := Dp.ev (A := A); have d2 := Dp.od (A := A)
  have both : ∀ a : Pow A, ¬ (Ev a ∧ Od a) := no_growth h (by dt [d1, d2]) fun a ⟨e, o⟩ => by
    obtain ⟨b, hb, eb⟩ := parity_inv.2 a o
    rcases parity_inv.1 a e with t | ⟨b', hb', o'⟩
    · exact absurd ⟨b, hb⟩ t
    · exact ⟨b, ⟨eb, od_eqv (hb'.trans hb.symm) o'⟩, grow hb⟩
  have one : ∀ a : Pow A, ¬ (¬ Ev a ∧ ¬ Od a) := no_growth h (by dt [d1, d2]) fun a ⟨e, o⟩ => by
    obtain ⟨b, hb⟩ := not_not.mp fun t : Top a => e (ev_top t)
    exact ⟨b, ⟨fun k => o (od_step hb k), fun k => e (ev_step hb k)⟩, grow hb⟩
  refine ⟨⟨Ev, d1⟩, fun a t => ev_top t, fun a b hb => ⟨fun k l => both a ⟨k, od_step hb l⟩, fun k => ?_⟩⟩
  exact ev_step hb (by by_contra l; exact one b ⟨k, l⟩)
end

/-! ## The universe at two levels -/

theorem univ_set : ∃ s : U, ∀ m, E m s := by
  obtain ⟨s, h⟩ := cut (fun _ => G.M.N.interRel) 0 (P := fun z => z = z) (.eq 0 0 rfl)
  exact ⟨s, fun m => (h m).mpr rfl⟩

/-- The universe placed at a given level. -/
@[reducible] noncomputable def atLevel (l : ℕ) : Int U where
  lv := l
  el x := x
  inj h := h
  set := Classical.choose univ_set
  mem m := iff_of_true (Classical.choose_spec univ_set m) ⟨m, rfl⟩

def V : Type := U
def V' : Type := U
noncomputable instance : Int V := atLevel 0
noncomputable instance : Int V' := atLevel 1

/-- Typical ambiguity for one closed sentence. The definitions only use
differences of levels, so both sides are the same statement. -/
theorem ambiguity (p : Prop) : (∃ Z : Pow (Pow V), Good Z ∧ (Z .em ↔ p)) →
    ∃ Z : Pow (Pow V'), Good Z ∧ (Z .em ↔ p) := fun h => h

/-- A set of points is a point one level up. -/
noncomputable def down (s : Pow V) : V' := code s
theorem Df.down : Df down := by
  obtain ⟨s, hs⟩ := Df.id' (A := Pow V)
  refine Df.of_graph (R := fun s (x : V') => ∀ a : V, s a ↔ E a x) ?_ fun s x => ?_
  · refine .of (fun _ => Int.set (Pow V)) (fun m => ∃ s, ∃ x, oab (Pow V) V' s x = m ∧
        ∀ a, E a s ↔ E a x)
      ((Sd.ex 1 (Sd.ex 1 ((Sd.oab (A := Pow V) (B := V') 1 2 0 rfl rfl rfl).and
        (Sd.all 0 ((Sd.mem 3 1 rfl).iff (.mem 3 2 rfl)))))).congr fun v => Iff.rfl) ?_
    rintro ⟨s, x⟩
    constructor
    · exact fun h => ⟨_, _, rfl, fun a => (code_el s a).trans (h a)⟩
    · rintro ⟨t, y, e, h⟩ a
      obtain ⟨rfl, rfl⟩ := oab_inj (show oab (Pow V) V' t y = oab (Pow V) V' (Int.el s) (Int.el x) from e)
      exact (code_el s a).symm.trans (h a)
  · constructor
    · rintro rfl a; exact (code_el s a).symm
    · exact fun h => uext fun a => (code_el s a).trans (h a)
theorem down_inj {s t : Pow V} (h : down s = down t) : s = t := Int.inj (A := Pow V) h
theorem down_onto (x : V') : ∃ s, down s = x :=
  ⟨⟨fun a : V => E a x, x, fun _ => Iff.rfl⟩, uext fun a => code_el (A := V) _ a⟩

noncomputable def drop (s : Pow (Pow V)) : Pow V' := s.map down Df.down
theorem Df.drop {X : Type} [Int X] {f : X → Pow (Pow V)} (hf : Df f) : Df fun x => drop (f x) := by
  unfold Typed.drop; dt
attribute [tfn] Df.drop
theorem eqv_drop (s : Pow (Pow V)) : Eqv s (drop s) :=
  .graph Df.down (fun _ _ _ _ => down_inj) fun _ => Iff.rfl

theorem univ_infinite : ¬ Finite (Un V) := by
  intro fin
  obtain ⟨Z, gZ⟩ := good_exists fin
  obtain ⟨Z', gZ', e⟩ := ambiguity _ ⟨Z, gZ, Iff.rfl⟩
  have th : ∀ a : Pow V, Eqv a (drop (usc a)) := fun a => (eqv_usc a).trans (eqv_drop _)
  have top : ∀ a : Pow V, Top a → Top (drop (pw a)) := by
    rintro a t ⟨d, hd⟩
    rcases (fin.sub (t := a) fun _ _ => trivial).pw.compare (Un V) with l | l
    · obtain ⟨b, _, hb⟩ := l.range; exact t ⟨b, hb.symm⟩
    · have l1 := (l.trans_le (eqv_drop _).le).pw.trans_le hd.symm.le
      have l2 : Le d (pw (Un V)) := by
        refine .trans (.of_sub (b := drop (pw (Un V))) fun x _ => ?_) (eqv_drop _).symm.le
        obtain ⟨s, h⟩ := down_onto x; exact ⟨s, fun _ _ => trivial, h⟩
      exact fin.pw.not_lt (l1.trans_le l2)
  let Z1 : Pow (Pow V) := ⟨fun a => ¬ Z' (drop (usc a)), by dt⟩
  have g1 : Good Z1 := by
    constructor
    · intro a t
      exact (not_congr (gZ'.2 _ _ ((eqv_drop (pw a)).symm.trans (th a).pw))).mpr
        (not_not.mpr (gZ'.1 _ (top a t)))
    · intro a b h
      exact not_congr (gZ'.2 _ _ ((th b).symm.trans (h.trans (th a).pw)))
  have h1 := good_unique fin gZ g1 .em
  have h2 : drop (usc (.em : Pow V)) = .em := Pow.ext fun x =>
    ⟨fun ⟨_, ⟨_, h, _⟩, _⟩ => h, False.elim⟩
  have h3 : Z1 .em ↔ ¬ Z' .em := by
    change ¬ Z' (drop (usc .em)) ↔ _; rw [h2]
  rw [h3, e] at h1
  exact iff_not_self h1

/-! ## Numbers as sizes of finite sets -/

noncomputable def cls (a : Pow V) : Pow (Pow V) := ⟨fun b => Eqv a b, by dt⟩
theorem Df.cls {X : Type} [Int X] {f : X → Pow V} (hf : Df f) : Df fun x => cls (f x) := by
  unfold Typed.cls; dt
attribute [tfn] Df.cls
theorem cls_eq {a b : Pow V} : cls a = cls b ↔ Eqv a b :=
  ⟨fun h => by have : (cls b) b := .refl b
               rw [← h] at this; exact this,
    fun h => Pow.ext fun _ => ⟨h.symm.trans, h.trans⟩⟩

def Num (c : Pow (Pow V)) : Prop := ∃ a : Pow V, Finite a ∧ cls a = c
theorem Dp.num : Dp Num := by unfold Num; dt
def N : Type := {c : Pow (Pow V) // Num c}
noncomputable instance : Int N := Int.sub Dp.num
noncomputable def size (a : Pow V) (h : Finite a) : N := ⟨cls a, a, h, rfl⟩
theorem size_cases (n : N) : ∃ a h, n = size a h := by
  obtain ⟨_, a, h, rfl⟩ := n; exact ⟨a, h, rfl⟩
theorem size_eq {a b : Pow V} {h k} : size a h = size b k ↔ Eqv a b :=
  Subtype.ext_iff.trans cls_eq
noncomputable def zero : N := size .em .em

theorem Finite.missing {a : Pow V} (h : Finite a) : ∃ x, ¬ a x := by
  by_contra n; push Not at n
  exact univ_infinite (h.sub fun x _ => n x)

def Nx (n m : N) : Prop := ∃ a x, Finite a ∧ ¬ a x ∧ cls a = n.1 ∧ cls (a.ins x) = m.1
theorem eqv_ins {a a' : Pow V} {x x'} (hx : ¬ a x) (hx' : ¬ a' x') (h : Eqv a a') :
    Eqv (a.ins x) (a'.ins x') := by
  obtain ⟨r, h, o⟩ := h
  refine ⟨_, h.extend hx fun u k => hx' (h.1 _ _ k).2, ?_⟩
  rintro z (rfl | k)
  · exact ⟨x, .inl rfl⟩
  · exact (o z k).imp fun _ => .inr
theorem nx_exists (n : N) : ∃ m, ∀ k, Nx n k ↔ k = m := by
  obtain ⟨a, h, rfl⟩ := size_cases n
  obtain ⟨x, hx⟩ := h.missing
  refine ⟨size _ (h.ins x), fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨b, y, _, hy, e, e'⟩
    exact Subtype.ext (e'.symm.trans (cls_eq.mpr (eqv_ins hy hx (cls_eq.mp e))))
  · rintro rfl; exact ⟨a, x, h, hx, rfl, rfl⟩
noncomputable def S (n : N) : N := Classical.choose (nx_exists n)
theorem S_spec {n k : N} : Nx n k ↔ k = S n := Classical.choose_spec (nx_exists n) k
theorem S_size {a : Pow V} {x : V} (h : Finite a) (hx : ¬ a x) :
    S (size a h) = size _ (h.ins x) := (S_spec.mp ⟨a, x, h, hx, rfl, rfl⟩).symm

theorem Df.nval {X : Type} [Int X] {f : X → N} (hf : Df f) : Df fun x => (f x).1 :=
  Df.val (h := Dp.num) hf
theorem Df.S0 : Df S := by
  have v := Df.nval (Df.id' (A := N))
  exact Df.of_graph (R := Nx) (by unfold Nx; dt [v]) fun n k => eq_comm.trans S_spec.symm

theorem S_ne (n : N) : S n ≠ zero := by
  obtain ⟨a, h, rfl⟩ := size_cases n
  obtain ⟨x, hx⟩ := h.missing
  rw [S_size h hx]; intro e
  obtain ⟨r, k, _⟩ := size_eq.mp e
  obtain ⟨y, l⟩ := k.2.1 x (.inl rfl); exact (k.1 _ _ l).2
theorem S_inj {m n : N} (e : S m = S n) : m = n := by
  obtain ⟨a, h, rfl⟩ := size_cases m; obtain ⟨b, k, rfl⟩ := size_cases n
  obtain ⟨x, hx⟩ := h.missing; obtain ⟨y, hy⟩ := k.missing
  rw [S_size h hx, S_size k hy, size_eq] at e
  have key : ∀ {a b : Pow V} {x y}, Finite b → ¬ a x → ¬ b y → Eqv (a.ins x) (b.ins y) → ¬ Lt a b := by
    rintro a b x y k hx hy e ⟨r, h, z, hz, m⟩
    have := h.extend hx m
    rw [ins_old hz] at this
    exact k.no_emb y hy (e.symm.le.trans ⟨_, this⟩)
  rw [size_eq]
  rcases h.compare b with ⟨r, l⟩ | l
  · refine ⟨r, l, ?_⟩
    by_contra o; push Not at o
    obtain ⟨z, hz, m⟩ := o
    exact key k hx hy e ⟨r, l, z, hz, m⟩
  · exact absurd l (key h hy hx e.symm)

theorem ind {P : N → Prop} (d : Dp P) (h0 : P zero) (hs : ∀ n, P n → P (S n)) (n : N) : P n := by
  have v := Df.nval (Df.id' (A := N))
  have k : Dp fun a : Pow V => ∃ n : N, n.1 = cls a ∧ P n := by dt [d, v]
  obtain ⟨a, h, rfl⟩ := size_cases n
  obtain ⟨m, e, hm⟩ := h.ind k ⟨zero, rfl, h0⟩ (by
    rintro t x ft ⟨m, e, hm⟩
    by_cases hx : t x
    · rw [ins_old hx]; exact ⟨m, e, hm⟩
    · obtain rfl : m = size t ft := Subtype.ext e
      exact ⟨_, by rw [S_size ft hx]; rfl, hs _ hm⟩)
  obtain rfl : m = size a h := Subtype.ext e
  exact hm
end ExactMac.Typed
