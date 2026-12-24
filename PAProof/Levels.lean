import PAProof.NFIn
import PAProof.Quot

/-!
# The levels, for all numbers of a model of PA

Inside a definable model of NF, level 0 is the set of its numbers with binary
membership. Each further level is the power set of the one before. Here the
levels are numbered by N, so they are given as sets of the model.
-/

namespace PAProof.Up
open ExactMac PAProof
variable [G : PAProof.Gnd] [W : Typed.Gnd] [cU : Cd Typed.U]
abbrev U := Typed.U
abbrev E : U → U → Prop := Typed.E
class DE : Prop where d : Dp fun p : U × U => E p.1 p.2
variable [dE : DE]
@[pdf] theorem Dp.E' {X : Type} [Cd X] {f g : X → U} (h : Df f) (k : Df g) : Dp fun x => E (f x) (g x) :=
  dE.d.comp2 h k
omit cU dE in
theorem uext {x y : U} (h : ∀ z, E z x ↔ E z y) : x = y := Typed.uext h

/-- The ordered pair. -/
noncomputable def kp (x y : U) : U := Typed.ord 0 0 x y
omit cU dE in
theorem kp_inj {a b c d : U} (h : kp a b = kp c d) : a = c ∧ b = d := Typed.ord_inj h
@[pdf] theorem Df.up2' {X : Type} [Cd X] {f g : X → U} (h : Df f) (k : Df g) : Df fun x => Typed.up2 (f x) (g x) := by
  refine Df.comp2 (R := Typed.up2) (Df.of_graph (R := fun p u => ∀ z, E z u ↔ z = p.1 ∨ z = p.2) (by pdf) ?_) h k
  exact fun p u => ⟨fun e z => e ▸ Typed.up2_mem _ _ z, fun h => uext fun z => (Typed.up2_mem _ _ z).trans (h z).symm⟩
@[pdf] theorem Df.kp' {X : Type} [Cd X] {f g : X → U} (h : Df f) (k : Df g) : Df fun x => kp (f x) (g x) := by
  unfold kp Typed.ord Typed.lift; pdf
def Rel (Q x y : U) : Prop := E (kp x y) Q
@[pdf] theorem Dp.Rel' {X : Type} [Cd X] {q f g : X → U} (hq : Df q) (h : Df f) (k : Df g) :
    Dp fun x => Rel (q x) (f x) (g x) := by unfold Rel; pdf

/-- The members of a set, as an internal type. -/
def El (A : U) : Type := {x : U // E x A}
@[reducible] instance (A : U) : Typed.Int (El A) where
  lv := 0
  el := Subtype.val
  inj := Subtype.ext
  set := A
  mem m := ⟨fun h => ⟨⟨m, h⟩, rfl⟩, fun ⟨a, e⟩ => e ▸ a.2⟩
omit cU dE in
theorem dRel (A Q : U) : Typed.Dp fun p : El A × El A => Rel Q p.1.1 p.2.1 := ⟨Q, fun _ => Iff.rfl⟩
omit cU dE in
theorem dMem (A b : U) : Typed.Dp fun x : El A => E x.1 b := ⟨b, fun _ => Iff.rfl⟩
omit cU dE in
/-- An internal predicate on the members of A gives a subset of A. -/
theorem col {A : U} {P : El A → Prop} (h : Typed.Dp P) : ∃ s, (∀ z, E z s → E z A) ∧ ∀ x, E x.1 s ↔ P x := by
  refine ⟨Typed.code ⟨P, h⟩, fun z hz => ?_, fun x => Typed.code_el (A := El A) ⟨P, h⟩ x⟩
  obtain ⟨a, rfl, _⟩ := (Typed.code_mem _ _).mp hz; exact a.2
omit cU dE in
theorem col2 {A : U} {P : Typed.Pow (El A) → Prop} (h : Typed.Dp P) :
    ∃ s, (∀ z, E z s → ∀ y, E y z → E y A) ∧ ∀ x : Typed.Pow (El A), E (Typed.code x) s ↔ P x := by
  refine ⟨Typed.code ⟨P, h⟩, fun z hz y hy => ?_, fun x => Typed.code_el (A := Typed.Pow (El A)) ⟨P, h⟩ x⟩
  obtain ⟨a, rfl, _⟩ := (Typed.code_mem _ _).mp hz
  obtain ⟨b, rfl, _⟩ := (Typed.code_mem a y).mp hy; exact b.2
/-- A subset of A as an internal subset. -/
def sub (A s : U) : Typed.Pow (El A) := ⟨fun x => E x.1 s, dMem A s⟩
omit cU dE in
theorem code_sub {A s : U} (h : ∀ z, E z s → E z A) : Typed.code (sub A s) = s := Typed.uext fun z => by
  refine (Typed.code_mem _ z).trans ⟨?_, fun hz => ⟨⟨z, h z hz⟩, rfl, hz⟩⟩
  rintro ⟨a, rfl, k⟩; exact k

/-! ## The sequence of levels -/

/-- (A',Q') is the level after (A,Q). -/
def Step (p p' : U × U) : Prop := (∀ m, E m p'.1 ↔ ∀ z, E z m → E z p.1) ∧
  ∀ t s, (∀ z, E z t → E z p.1) → (∀ z, E z s → E z p.1) →
    (Rel p'.2 t s ↔ ∃ x, E x s ∧ ∀ z, E z t ↔ E z p.1 ∧ Rel p.2 z x)
theorem dStep : Dp fun p : (U × U) × (U × U) => Step p.1 p.2 := by unfold Step; pdf
omit cU dE in
theorem step_ex (p : U × U) : ∃ p', Step p p' := by
  obtain ⟨A, Q⟩ := p
  obtain ⟨A', hA⟩ := Typed.sub_set (A := El A)
  obtain ⟨R, hR⟩ : ∃ R : El A → El A → Prop, R = fun x y => Rel Q x.1 y.1 := ⟨_, rfl⟩
  have hq : Typed.Dp fun p : El A × El A => R p.1 p.2 := by rw [hR]; exact dRel A Q
  have d : Typed.Dp fun p : Typed.Pow (El A) × Typed.Pow (El A) => ∃ x, p.2 x ∧ ∀ z, p.1 z ↔ R z x := by
    dt
  refine ⟨(A', Typed.code ⟨_, d⟩), hA, fun t s ht hs => ?_⟩
  have k := Typed.code_el (A := Typed.Pow (El A) × Typed.Pow (El A)) ⟨_, d⟩ (sub A t, sub A s)
  have e : Typed.Int.el (sub A t, sub A s) = kp t s := by
    change kp (Typed.code (sub A t)) (Typed.code (sub A s)) = _
    rw [code_sub ht, code_sub hs]
  rw [e] at k; subst hR
  refine k.trans ⟨?_, ?_⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨x.1, h1, fun z => ⟨fun h => ⟨ht z h, (h2 ⟨z, ht z h⟩).mp h⟩, fun h => (h2 ⟨z, h.1⟩).mpr h.2⟩⟩
  · rintro ⟨x, h1, h2⟩
    exact ⟨⟨x, hs x h1⟩, h1, fun z => (h2 z.1).trans (and_iff_right z.2)⟩

/-- Level zero: the numbers of the model with binary membership. -/
theorem zero_ex : ∃ p : U × U, (∀ m, E m p.1 ↔ ∃ n : Typed.N, Typed.Int.el n = m) ∧
    ∀ u v : Typed.N, Rel p.2 (Typed.Int.el u) (Typed.Int.el v) ↔ Typed.bits v u := by
  have d : Typed.Dp fun p : Typed.N × Typed.N => Typed.bits p.2 p.1 := by dt
  obtain ⟨Q, hQ⟩ := d
  refine ⟨(Typed.Int.set Typed.N, Q), Typed.Int.mem, fun u v => ((hQ (u, v)).trans (iff_of_eq ?_)).symm⟩
  unfold Rel; refine congrArg (fun x => E x Q) ?_
  rw [Typed.el_pair]
  simp only [Typed.oab, max_self, Nat.sub_self]; rfl

theorem seq_ex : ∃ F : N → N → U × U, (Df fun p : N × N => F p.1 p.2) ∧
    (∀ x, F x 0 = Classical.choose zero_ex) ∧ ∀ x n, Step (F x n) (F x (n+1)) := by
  obtain ⟨f, df, hf⟩ := skolem (R := fun p p' : U × U => Step p p') dStep step_ex
  obtain ⟨F, d, h0, hs⟩ := rec_ex (X := N) (A := U × U) (a0 := fun _ => Classical.choose zero_ex)
    (h := fun _ _ y => f y) (.const _) (by pdf)
  exact ⟨F, d, h0, fun x n => by rw [hs]; exact hf _⟩
noncomputable def A (i : N) : U := (Classical.choose seq_ex 0 i).1
noncomputable def Q (i : N) : U := (Classical.choose seq_ex 0 i).2
@[pdf] theorem Df.A' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => A (f x) := by
  have := (Classical.choose_spec seq_ex).1; unfold A; pdf
@[pdf] theorem Df.Q' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => Q (f x) := by
  have := (Classical.choose_spec seq_ex).1; unfold Q; pdf
theorem A_z {m : U} : E m (A 0) ↔ ∃ n : Typed.N, Typed.Int.el n = m := by
  unfold A; rw [(Classical.choose_spec seq_ex).2.1]; exact (Classical.choose_spec zero_ex).1 m
theorem Q_z (u v : Typed.N) : Rel (Q 0) (Typed.Int.el u) (Typed.Int.el v) ↔ Typed.bits v u := by
  unfold Q; rw [(Classical.choose_spec seq_ex).2.1]; exact (Classical.choose_spec zero_ex).2 u v
theorem A_S {i : N} {m : U} : E m (A (i+1)) ↔ ∀ z, E z m → E z (A i) :=
  ((Classical.choose_spec seq_ex).2.2 0 i).1 m
theorem Q_S {i : N} {t s : U} (ht : E t (A (i+1))) (hs : E s (A (i+1))) :
    Rel (Q (i+1)) t s ↔ ∃ x, E x s ∧ ∀ z, E z t ↔ E z (A i) ∧ Rel (Q i) z x :=
  ((Classical.choose_spec seq_ex).2.2 0 i).2 t s (A_S.mp ht) (A_S.mp hs)

/-- The members of an element of level i, as an element of level i+1. -/
theorem e_ex : ∃ F : N × U → U, Df F ∧ ∀ p z, E z (F p) ↔ E z (A p.1) ∧ Rel (Q p.1) z p.2 := by
  refine skolem (R := fun (p : N × U) t => ∀ z, E z t ↔ E z (A p.1) ∧ Rel (Q p.1) z p.2) (by pdf) fun p => ?_
  obtain ⟨a, ha⟩ := Typed.cut (Typed.cc (A p.1) p.2 (Q p.1) (Q p.1)) 0
    (P := fun z => E z (A p.1) ∧ ∃ y, y = p.2 ∧ ∃ q, E q (Q p.1) ∧ Typed.ord 0 0 z y = q)
    (((Typed.Sd.memc 0 0).and (Typed.Sd.ex 0 ((Typed.Sd.eqc 1 1).and
      (Typed.Sd.bex 2 2 (Typed.Sd.ord 0 1 2 rfl rfl))))).congr fun v => Iff.rfl)
  refine ⟨a, fun z => (ha z).trans (and_congr_right fun _ => ?_)⟩
  exact ⟨by rintro ⟨_, rfl, _, h, rfl⟩; exact h, fun h => ⟨_, rfl, _, h, rfl⟩⟩
noncomputable def e (i : N) (x : U) : U := Classical.choose e_ex (i, x)
@[pdf] theorem Df.e' {X : Type} [Cd X] {f : X → N} {g : X → U} (h : Df f) (k : Df g) : Df fun x => e (f x) (g x) := by
  have := (Classical.choose_spec e_ex).1; unfold e; pdf
theorem mem_e {i : N} {x z : U} : E z (e i x) ↔ E z (A i) ∧ Rel (Q i) z x := (Classical.choose_spec e_ex).2 (i, x) z
theorem e_in (i : N) (x : U) : E (e i x) (A (i+1)) := A_S.mpr fun _ h => (mem_e.mp h).1
theorem e_S {i : N} {s t : U} (hs : E s (A (i+1))) : E t (e (i+1) s) ↔ ∃ x, E x s ∧ t = e i x := by
  rw [mem_e]
  constructor
  · rintro ⟨ht, k⟩
    obtain ⟨x, h1, h2⟩ := (Q_S ht hs).mp k
    exact ⟨x, h1, uext fun z => (h2 z).trans mem_e.symm⟩
  · rintro ⟨x, h1, rfl⟩
    exact ⟨e_in i x, (Q_S (e_in i x) hs).mpr ⟨x, h1, fun z => mem_e⟩⟩
theorem e_inj {i : N} {x y : U} (hx : E x (A i)) (hy : E y (A i)) (h : e i x = e i y) : x = y := by
  refine ind (P := fun i => ∀ x y, E x (A i) → E y (A i) → e i x = e i y → x = y) (by pdf) ?_ ?_ i x y hx hy h
  · intro x y hx hy h
    obtain ⟨u, rfl⟩ := A_z.mp hx; obtain ⟨v, rfl⟩ := A_z.mp hy
    refine congrArg _ (Typed.bits_inj (Typed.Pow.ext fun w => ?_))
    have k : ∀ v : Typed.N, E (Typed.Int.el w) (e 0 (Typed.Int.el v)) ↔ Typed.bits v w := fun v =>
      mem_e.trans ((and_iff_right (A_z.mpr ⟨w, rfl⟩)).trans (Q_z w v))
    rw [← k, ← k, h]
  · intro i ih s t hs ht h
    have key : ∀ {s t}, E s (A (i+1)) → E t (A (i+1)) → e (i+1) s = e (i+1) t → ∀ x, E x s → E x t := by
      intro s t hs ht h x hx
      have : E (e i x) (e (i+1) s) := (e_S hs).mpr ⟨x, hx, rfl⟩
      rw [h] at this
      obtain ⟨y, hy, k⟩ := (e_S ht).mp this
      exact ih x y (A_S.mp hs x hx) (A_S.mp ht y hy) k ▸ hy
    exact uext fun x => ⟨key hs ht h x, key ht hs h.symm x⟩

/-! ## Going up n levels -/
theorem rs_ex : ∃ F : N × U → N → U, (Df fun p : (N × U) × N => F p.1 p.2) ∧ (∀ x, F x 0 = x.2) ∧
    ∀ x n, F x (n+1) = e (x.1 + n) (F x n) :=
  rec_ex (X := N × U) (A := U) (a0 := Prod.snd) (h := fun x n y => e (x.1 + n) y) (by pdf) (by pdf)
noncomputable def rs (i : N) (x : U) (n : N) : U := Classical.choose rs_ex (i, x) n
@[pdf] theorem Df.rs' {X : Type} [Cd X] {f k : X → N} {g : X → U} (h : Df f) (h' : Df g) (h'' : Df k) :
    Df fun x => rs (f x) (g x) (k x) := by
  have := (Classical.choose_spec rs_ex).1; unfold rs; pdf
@[simp] theorem rs_z (i : N) (x : U) : rs i x 0 = x := (Classical.choose_spec rs_ex).2.1 (i, x)
theorem rs_S (i : N) (x : U) (n : N) : rs i x (n+1) = e (i+n) (rs i x n) := (Classical.choose_spec rs_ex).2.2 (i, x) n
theorem rs_in {i : N} {x : U} (h : E x (A i)) (n : N) : E (rs i x n) (A (i+n)) :=
  ind (P := fun n => E (rs i x n) (A (i+n))) (by pdf) (by rw [rs_z, add_zero]; exact h)
    (fun n _ => by rw [rs_S, ← add_assoc]; exact e_in _ _) n
theorem rs_add (i : N) (x : U) (n m : N) : rs (i+n) (rs i x n) m = rs i x (n+m) :=
  ind (P := fun m => rs (i+n) (rs i x n) m = rs i x (n+m)) (by pdf) (by rw [rs_z, add_zero])
    (fun m h => by rw [rs_S, h, ← add_assoc n m 1, rs_S, add_assoc]) m
theorem rs_inj {i : N} {x y : U} (hx : E x (A i)) (hy : E y (A i)) {n : N} (h : rs i x n = rs i y n) : x = y := by
  refine ind (P := fun n => rs i x n = rs i y n → x = y) (by pdf) (by rw [rs_z, rs_z]; exact id) ?_ n h
  intro n ih h
  rw [rs_S, rs_S] at h
  exact ih (e_inj (rs_in hx n) (rs_in hy n) h)
theorem rs_1 (i : N) (x : U) : rs i x 1 = e i x := by
  have := rs_S i x 0; rwa [zero_add, add_zero, rs_z] at this
theorem rs_S' (i : N) (x : U) (n : N) : rs i x (n+1) = rs (i+1) (e i x) n := by
  rw [← rs_1, rs_add, add_comm]
end PAProof.Up
