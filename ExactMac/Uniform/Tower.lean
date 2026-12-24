import ExactMac.Internal.Tower
import Batteries.Tactic.OpenPrivate

/-!
# A tower whose height is a number of the model

Here n is a number inside the model of Mac, possibly nonstandard. The only
datum is a function t of the model on the numbers i ≤ n+1 with t 0 = P(ω)
and t (i+1) = P(P(t i)). Everything else about the levels is proved.
-/

namespace ExactMac.Internal.Uniform
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open private z0_empty s0_spec from ExactMac.Internal.Numbers

variable [G : Gnd]

/-! ## The set of numbers is the set ω of the model -/

theorem zero_empty (x : M) : ¬ E x (Int.el zero) := z0_empty x
theorem mem_S (a : N) (z : M) : E z (Int.el (S a)) ↔ E z (Int.el a) ∨ z = Int.el a := s0_spec a.1 z

theorem omega_trans (n : N) : ∀ z, E z (Int.el n) → E z (Int.set N) := by
  refine ind (P := fun n => ∀ z, E z (Int.el n) → E z (Int.set N)) ?_ ?_ ?_ n
  · exact .of (fun m => ∀ z, E z m → E z (Int.set N))
      (bdef_congr (bdef_all (.var 0) (bdef_mem (.var 1) (.constant (Int.set N)))) fun _ => Iff.rfl)
      fun _ => Iff.rfl
  · exact fun z h => (zero_empty z h).elim
  · intro n ih z h
    rcases (mem_S n z).mp h with h | rfl
    · exact ih z h
    · exact el_mem n

/-- F is, inside the model, a function t on the numbers up to n+1 with
t 0 = P(ω) and t (i+1) = P(P(t i)). -/
structure IsTower (n : N) (F : M) (t : N → M) : Prop where
  graph : ∀ i, LE i (S n) → ∀ x, E (ord (Int.el i) x) F ↔ x = t i
  base : ∀ z, E z (t zero) ↔ ∀ y, E y z → E y (Int.set N)
  next : ∀ i, LE i n → ∀ z, E z (t (S i)) ↔ ∀ y, E y z → ∀ u, E u y → E u (t i)

/-- A number n of the model and a tower of height n+1. -/
class Twr where
  n : N
  F : M
  t : N → M
  is : IsTower n F t

variable [H : Twr]
/-- The number n of the model. -/
abbrev ht : N := H.n

theorem bound : ∃ U V : M, (∀ i, LE i (S ht) → E (H.t i) U) ∧ ∀ x u, E u U → E x u → E x V := by
  obtain ⟨A, hA⟩ := G.h.union H.F
  obtain ⟨U, hU⟩ := G.h.union A
  obtain ⟨V, hV⟩ := G.h.union U
  refine ⟨U, V, fun i hi => ?_, fun x u h k => (hV x).mpr ⟨u, h, k⟩⟩
  have h := (H.is.graph i hi _).mpr rfl
  refine (hU _).mpr ⟨pair G.h.pair (Int.el i) (H.t i), (hA _).mpr ⟨_, h, ?_⟩, ?_⟩
  · exact (pair_mem G.h.pair _ _ _).mpr (.inr rfl)
  · exact (pair_mem G.h.pair _ _ _).mpr (.inr rfl)

noncomputable def UU : M := Classical.choose bound
noncomputable def VV : M := Classical.choose (Classical.choose_spec bound)
theorem UU_spec : ∀ i, LE i (S ht) → E (H.t i) UU := (Classical.choose_spec (Classical.choose_spec bound)).1
theorem VV_spec : ∀ x u, E u UU → E x u → E x VV := (Classical.choose_spec (Classical.choose_spec bound)).2

/-- All members of all levels. -/
def K : Type := {m : M // E m VV}
noncomputable instance : Int K where
  el := Subtype.val
  inj := Subtype.ext
  set := VV
  mem m := ⟨fun h => ⟨⟨m, h⟩, rfl⟩, by rintro ⟨a, rfl⟩; exact a.2⟩

theorem inK {i : N} (hi : LE i (S ht)) {x : M} (h : E x (H.t i)) : E x VV := VV_spec _ _ (UU_spec i hi) h

/-- Membership in level i. Beyond n+1 the last level is repeated. -/
def Lv (i : N) (x : K) : Prop :=
  (LE i (S ht) ∧ E x.1 (H.t i)) ∨ (¬ LE i (S ht) ∧ E x.1 (H.t (S ht)))

theorem Lv.at {i : N} (hi : LE i (S ht)) {x : K} : Lv i x ↔ E x.1 (H.t i) :=
  ⟨fun h => h.elim (fun h => h.2) fun h => absurd hi h.1, fun h => .inl ⟨hi, h⟩⟩

@[dfn] theorem dLv {A : Type} [Int A] {i : A → N} {x : A → K} (hi : Df i) (hx : Df x) :
    Dp fun a => Lv (i a) (x a) := by
  have h1 : Dp fun p : N × K => LE p.1 (S ht) ∧ E p.2.1 (H.t p.1) := by
    refine .of (fun m => ∃ i, E i (Int.set N) ∧ ∃ x, E x VV ∧ ord i x = m ∧
        (∃ j, E j (code ⟨fun j => LE j (S ht), .le Df.id' (.const _)⟩) ∧ j = i) ∧
        ∃ u, E u UU ∧ E x u ∧ ∃ w, E w H.F ∧ ord i u = w)
      (bdef_congr (bdef_ex (.constant (Int.set N)) (bdef_ex (.constant VV)
        (bdef_and (bord (.var 1) (.var 2) (.var 0))
          (bdef_and (bdef_ex (.constant (code ⟨fun j => LE j (S ht), .le Df.id' (.const _)⟩))
              (bdef_eq (.var 3) (.var 1)))
            (bdef_ex (.constant UU) (bdef_and (bdef_mem (.var 2) (.var 3))
              (bdef_ex (.constant H.F) (bord (.var 1) (.var 3) (.var 4)))))))))
        fun v => Iff.rfl) ?_
    rintro ⟨i, x⟩
    constructor
    · rintro ⟨h, k⟩
      exact ⟨_, el_mem i, _, x.2, rfl, ⟨_, (code_el _ i).mpr h, rfl⟩, _, UU_spec i h, k, _,
        (H.is.graph i h _).mpr rfl, rfl⟩
    · rintro ⟨i', _, x', _, e, ⟨_, h, rfl⟩, u, _, k, _, l, rfl⟩
      obtain ⟨rfl, rfl⟩ := ord_inj (show ord _ _ = ord (Int.el i) (Int.el x) from e)
      have h := (code_el _ i).mp h
      exact ⟨h, (H.is.graph i h u).mp l ▸ k⟩
  have h2 : Dp fun x : K => E x.1 (H.t (S ht)) := ⟨H.t (S ht), fun _ => Iff.rfl⟩
  have h : Dp fun p : N × K => Lv p.1 p.2 := by unfold Lv; df [h1, h2]
  exact h.comp2 (R := fun i x => Lv i x) hi hx

/-! ## The levels increase -/

theorem Lv.next {i : N} (hi : LE i ht) {x : K} :
    Lv (S i) x ↔ ∀ y, E y x.1 → ∀ u, E u y → ∃ h : E u VV, Lv i ⟨u, h⟩ := by
  rw [Lv.at hi.S', H.is.next i hi]
  refine forall_congr' fun y => imp_congr_right fun _ => forall_congr' fun u => imp_congr_right fun _ => ?_
  exact ⟨fun h => ⟨inK hi.succ h, (Lv.at hi.succ).mpr h⟩, fun ⟨_, h⟩ => (Lv.at hi.succ).mp h⟩

theorem Lv.top {i : N} (hi : ¬ LE i (S ht)) {x : K} : Lv i x ↔ E x.1 (H.t (S ht)) :=
  ⟨fun h => h.elim (fun h => absurd h.1 hi) fun h => h.2, fun h => .inr ⟨hi, h⟩⟩

theorem Lv.step : ∀ i x, Lv i x → Lv (S i) x := by
  refine ind (by df) ?_ ?_
  · intro x h
    rw [Lv.next (zero_le _)]
    intro y hy u hu
    have hy := (H.is.base _).mp ((Lv.at (zero_le _)).mp h) y hy
    obtain ⟨n, rfl⟩ := (Int.mem _).mp hy
    have : E u (H.t zero) := (H.is.base u).mpr fun w hw => by
      obtain ⟨m, rfl⟩ := (Int.mem _).mp (omega_trans n u hu)
      exact omega_trans m w hw
    exact ⟨inK (zero_le _) this, (Lv.at (zero_le _)).mpr this⟩
  · intro i ih x h
    by_cases k : LE (S i) ht
    · rw [Lv.next k]
      rw [Lv.next ((LE.step i).trans k)] at h
      exact fun y hy u hu => (h y hy u hu).imp fun _ => ih _
    · have k' : ¬ LE (S (S i)) (S ht) := fun h => k (LT.of_S h)
      rw [Lv.top k']
      by_cases e : LE (S i) (S ht)
      · rcases e.cases with e | ⟨c, e, l⟩
        · rw [e]; exact (Lv.at (by rw [e]; exact .refl _)).mp h
        · exact absurd (S_inj e ▸ l) k
      · exact (Lv.top e).mp h

theorem Lv.mono {i k : N} (h : LE i k) {x : K} (hx : Lv i x) : Lv k x :=
  h ⟨fun k => Lv k x, by df⟩ (fun k => Lv.step k x) hx
theorem Lv.last {i : N} {x : K} (h : Lv i x) : Lv (S ht) x := by
  by_cases k : LE i (S ht)
  · exact h.mono k
  · exact (Lv.at (.refl _)).mpr ((Lv.top k).mp h)

/-! ## The levels as types -/

def T (i : N) : Type := {x : K // Lv i x}
noncomputable instance (i : N) : Int (T i) := Int.sub (dLv (Df.const i) Df.id')
theorem T.dval {A : Type} [Int A] {i : N} {f : A → T i} (h : Df f) : Df fun a => (f a).1 :=
  Df.val (h := dLv (Df.const i) Df.id') h
theorem T.dinto {A : Type} [Int A] {i : N} {f : A → T i} (h : Df fun a => (f a).1) : Df f :=
  Df.into (h := dLv (Df.const i) Df.id') h

theorem T.dv {i : N} : Df fun a : T i => a.1 := T.dval Df.id'

/-- Inclusion of a level in the last one. -/
def inc (i : N) (x : T i) : T (S ht) := ⟨x.1, x.2.last⟩
theorem dinc (i : N) : Df (inc i) := T.dinto T.dv
theorem inc_inj {i : N} {a b : T i} (h : inc i a = inc i b) : a = b :=
  Subtype.ext (congrArg (fun x : T (S ht) => x.1) h)
theorem inc_mono {i k : N} (h : LE i k) (s : T i) : ∃ t, inc k t = inc i s := ⟨⟨s.1, s.2.mono h⟩, rfl⟩

abbrev Q (n : N) : Type := Pow (T n)
theorem dE {A B : Type} [Int A] [Int B] : Dp fun p : A × B => E (Int.el p.2) (Int.el p.1) := by
  refine .of (fun m => ∃ a, E a (Int.set A) ∧ ∃ b, E b (Int.set B) ∧ ord a b = m ∧ E b a)
    (bdef_congr (bdef_ex (.constant (Int.set A)) (bdef_ex (.constant (Int.set B))
      (bdef_and (bord (.var 1) (.var 2) (.var 0)) (bdef_mem (.var 2) (.var 1))))) fun v => Iff.rfl) ?_
  rintro ⟨a, b⟩
  constructor
  · exact fun h => ⟨_, el_mem a, _, el_mem b, rfl, h⟩
  · rintro ⟨_, _, _, _, e, h⟩
    obtain ⟨rfl, rfl⟩ := ord_inj (show ord _ _ = ord (Int.el a) (Int.el b) from e); exact h

/-- A member of level k+1, read as a set of subsets of level k. -/
def opn {k : N} (x : T (S k)) : Pow (Q k) := ⟨fun s => E (Int.el s) (Int.el x), dE.slice x⟩
theorem Df.opn0 {k : N} : Df (opn : T (S k) → Pow (Q k)) := Df.lam dE

theorem el_level {k : N} (hk : LE k (S ht)) (u : M) : (∃ a : T k, Int.el a = u) ↔ E u (H.t k) :=
  ⟨fun ⟨a, e⟩ => e ▸ (Lv.at hk).mp a.2, fun h => ⟨⟨⟨u, inK hk h⟩, (Lv.at hk).mpr h⟩, rfl⟩⟩

theorem opn_inj {k : N} (hk : LE k ht) {x y : T (S k)} (h : opn x = opn y) : x = y := by
  have key : ∀ x y : T (S k), opn x = opn y → ∀ z, E z (Int.el x) → E z (Int.el y) := by
    intro x y h z hz
    have hx := (H.is.next k hk _).mp ((Lv.at hk.S').mp x.2) z hz
    let s : Q k := ⟨fun a => E (Int.el a) z, z, fun _ => Iff.rfl⟩
    have e : Int.el s = z := G.h.ext _ _ fun u => (code_mem s u).trans
      ⟨fun ⟨a, e, h⟩ => e ▸ h, fun h => by
        obtain ⟨a, rfl⟩ := (el_level hk.succ u).mpr (hx u h); exact ⟨a, rfl, h⟩⟩
    have : opn x s := show E (Int.el s) _ from e ▸ hz
    rw [h] at this; exact e ▸ this
  exact Int.inj (G.h.ext _ _ fun z => ⟨key x y h z, key y x h.symm z⟩)

theorem opn_onto {k : N} (hk : LE k ht) (s : Pow (Q k)) : ∃ x : T (S k), opn x = s := by
  have h : E (code s) (H.t (S k)) := (H.is.next k hk _).mpr fun y hy u hu => by
    obtain ⟨q, rfl, _⟩ := (code_mem s y).mp hy
    obtain ⟨a, rfl, _⟩ := (code_mem q u).mp hu
    exact (el_level hk.succ _).mp ⟨a, rfl⟩
  obtain ⟨x, hx⟩ := (el_level hk.S' _).mpr h
  exact ⟨x, Pow.ext fun q => by change E _ (Int.el x) ↔ _; rw [hx]; exact code_el s q⟩

/-- A one-to-one internal map onto has an internal inverse. -/
theorem inverse {A B : Type} [Int A] [Int B] {f : A → B} (hf : Df f) (i : ∀ {a b}, f a = f b → a = b)
    (o : ∀ b, ∃ a, f a = b) : ∃ g : B → A, Df g ∧ (∀ b, f (g b) = b) ∧ ∀ a, g (f a) = a := by
  choose g hg using o
  exact ⟨g, Df.of_graph (R := fun b a => f a = b) (by df) fun b a =>
    ⟨fun h => h ▸ hg b, fun h => i ((hg b).trans h.symm)⟩, hg, fun a => i (hg _)⟩

theorem rich_iso {A B : Type} [Int A] [Int B] (R : Rich A) {f : A → B} (hf : Df f)
    (i : ∀ {a b}, f a = f b → a = b) (o : ∀ b, ∃ a, f a = b) : Nonempty (Rich B) := by
  obtain ⟨g, dg, h1, h2⟩ := inverse hf i o
  have := R.dnu; have := R.dpr
  exact ⟨{ nu := fun n => f (R.nu n), dnu := by df, nu_inj := fun h => R.nu_inj (i h)
           pr := fun a b => f (R.pr (g a) (g b)), dpr := by df
           pr_inj := fun {a b c d} h => by
            obtain ⟨e, e'⟩ := R.pr_inj (i h)
            exact ⟨by rw [← h1 a, e, h1], by rw [← h1 b, e', h1]⟩ }⟩

/-- Codes of sets of subsets of level k in level k+1. -/
theorem cls {k : N} (hk : LE k ht) : ∃ c : Pow (Q k) → T (S k), Df c ∧ (∀ {a b}, c a = c b → a = b) ∧
    ∀ x, ∃ s, c s = x := by
  obtain ⟨c, dc, h1, h2⟩ := inverse (Df.opn0 (k := k)) (opn_inj hk) (opn_onto hk)
  exact ⟨c, dc, fun {a b} h => by rw [← h1 a, h, h1], fun x => ⟨_, h2 x⟩⟩

/-! ## Every level has a pairing: an induction inside the model -/

/-- ν and π are, on level k, an injection of ω and a pairing. -/
def RichAt (k : N) (ν : Pow (N × K)) (π : Pow (K × K × K)) : Prop :=
  (∀ m, ∃ x, Lv k x ∧ ν (m, x)) ∧ (∀ m x y, ν (m, x) → ν (m, y) → x = y) ∧
  (∀ m m' x, ν (m, x) → ν (m', x) → m = m') ∧
  (∀ a b, Lv k a → Lv k b → ∃ x, Lv k x ∧ π (a, b, x)) ∧
  (∀ a b x y, π (a, b, x) → π (a, b, y) → x = y) ∧
  (∀ a b c d x, π (a, b, x) → π (c, d, x) → a = c ∧ b = d)

theorem rich_at (k : N) : Nonempty (Rich (T k)) ↔ ∃ ν π, RichAt k ν π := by
  have dv : Df fun a : T k => a.1 := T.dval Df.id'
  constructor
  · rintro ⟨R⟩
    have d1 := R.dnu; have d2 := R.dpr
    refine ⟨⟨fun p => ∃ y : T k, R.nu p.1 = y ∧ y.1 = p.2, by df⟩,
      ⟨fun p => ∃ a b : T k, a.1 = p.1 ∧ b.1 = p.2.1 ∧ (R.pr a b).1 = p.2.2, by df⟩,
      fun m => ⟨_, (R.nu m).2, _, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rintro m x y ⟨a, h, e⟩ ⟨b, h', e'⟩; exact e.symm.trans ((congrArg _ (h.symm.trans h')).trans e')
    · rintro m m' x ⟨a, h, e⟩ ⟨b, h', e'⟩
      exact R.nu_inj (h.trans ((Subtype.ext (e.trans e'.symm)).trans h'.symm))
    · exact fun a b ha hb => ⟨_, (R.pr ⟨a, ha⟩ ⟨b, hb⟩).2, _, _, rfl, rfl, rfl⟩
    · rintro _ _ _ _ ⟨a, b, rfl, rfl, rfl⟩ ⟨a', b', e, e', rfl⟩
      rw [show a' = a from Subtype.ext e, show b' = b from Subtype.ext e']
    · rintro _ _ _ _ _ ⟨a, b, rfl, rfl, rfl⟩ ⟨a', b', rfl, rfl, e⟩
      obtain ⟨rfl, rfl⟩ := R.pr_inj (Subtype.ext e); exact ⟨rfl, rfl⟩
  · rintro ⟨ν, π, h1, h2, h3, h4, h5, h6⟩
    choose nu n1 n2 using h1
    choose pr p1 p2 using fun a b : T k => h4 a.1 b.1 a.2 b.2
    exact ⟨{ nu := fun m => ⟨nu m, n1 m⟩
             dnu := Df.of_graph (R := fun m (x : T k) => ν (m, x.1)) (by df) fun m x =>
              ⟨fun h => h ▸ n2 m, fun h => Subtype.ext (h2 m _ _ (n2 m) h)⟩
             nu_inj := fun {m m'} h => h3 _ _ _ (n2 m) (by
              rw [show nu m = nu m' from congrArg (fun x : T k => x.1) h]; exact n2 m')
             pr := fun a b => ⟨pr a b, p1 a b⟩
             dpr := Df.of_graph (R := fun (p : T k × T k) (x : T k) => π (p.1.1, p.2.1, x.1)) (by df)
              fun p x => ⟨fun h => h ▸ p2 p.1 p.2, fun h => Subtype.ext (h5 _ _ _ _ (p2 p.1 p.2) h)⟩
             pr_inj := fun {a b c d} h => by
              have := h6 _ _ _ _ _ (p2 a b) (by
                rw [show pr a b = pr c d from congrArg (fun x : T k => x.1) h]; exact p2 c d)
              exact ⟨Subtype.ext this.1, Subtype.ext this.2⟩ }⟩

theorem rich_zero : Nonempty (Rich (T zero)) := by
  obtain ⟨R⟩ := rich_base
  have mem : ∀ s : Pow N, E (code s) (H.t zero) := fun s => (H.is.base _).mpr fun y hy => by
    obtain ⟨a, rfl, _⟩ := (code_mem s y).mp hy; exact el_mem a
  let g : T zero → Pow N := fun x => ⟨fun m => E (Int.el m) (Int.el x), dE.slice x⟩
  have dg : Df g := Df.lam dE
  have gi : ∀ {a b}, g a = g b → a = b := by
    have key : ∀ a b, g a = g b → ∀ z, E z (Int.el a) → E z (Int.el b) := by
      intro a b h z hz
      obtain ⟨m, rfl⟩ := (Int.mem _).mp ((H.is.base _).mp ((Lv.at (zero_le _)).mp a.2) z hz)
      have : g a m := hz
      rw [h] at this; exact this
    exact fun {a b} h => Int.inj (G.h.ext _ _ fun z => ⟨key a b h z, key b a h.symm z⟩)
  have go : ∀ s, ∃ a, g a = s := fun s => by
    obtain ⟨x, hx⟩ := (el_level (zero_le _) _).mpr (mem s)
    exact ⟨x, Pow.ext fun q => by change E _ (Int.el x) ↔ _; rw [hx]; exact code_el s q⟩
  obtain ⟨c, dc, h1, h2⟩ := inverse dg gi go
  exact rich_iso R dc (fun {a b} h => by rw [← h1 a, h, h1]) fun x => ⟨_, h2 x⟩

theorem rich_T (i : N) : Nonempty (Rich (T i)) := by
  have low : ∀ i, LE i (S ht) → ∃ ν π, RichAt i ν π := by
    refine ind (by unfold RichAt; df) (fun _ => (rich_at _).mp rich_zero) fun i ih h => ?_
    obtain ⟨r⟩ := (rich_at i).mpr (ih ((LE.step i).trans h))
    obtain ⟨r⟩ := rich_pow r; obtain ⟨r⟩ := rich_pow r
    obtain ⟨c, dc, ci, co⟩ := cls (k := i) (LT.of_S h)
    exact (rich_at _).mp (rich_iso r dc ci co)
  by_cases h : LE i (S ht)
  · exact (rich_at i).mpr (low i h)
  · obtain ⟨r⟩ := (rich_at (S ht)).mpr (low _ (.refl _))
    exact rich_iso r (f := fun x => (⟨x.1, (Lv.top h).mpr ((Lv.at (.refl _)).mp x.2)⟩ : T i))
      (T.dinto T.dv) (fun h => Subtype.ext (congrArg (fun x : T i => x.1) h))
      fun x => ⟨⟨x.1, x.2.last⟩, rfl⟩

noncomputable def RT (n : N) : Rich (T n) := Classical.choice (rich_T n)
noncomputable def RQ (n : N) : Rich (Q n) := Classical.choice (rich_pow (RT n))

theorem Emb.le {a b : N} (h : LE a b) : Emb (T a) (T b) :=
  ⟨fun x => ⟨x.1, x.2.mono h⟩, T.dinto T.dv, fun h =>
    Subtype.ext (congrArg (fun x : T b => x.1) h)⟩

/-- Eight sets of coordinates coded by one member of a level. -/
theorem code8 {A1 A2 A3 A4 A5 A6 A7 A8 : Type} [Int A1] [Int A2] [Int A3] [Int A4] [Int A5]
    [Int A6] [Int A7] [Int A8] {k : N} (hk : LE k ht) (h1 : Emb A1 (Q k)) (h2 : Emb A2 (Q k))
    (h3 : Emb A3 (Q k)) (h4 : Emb A4 (Q k)) (h5 : Emb A5 (Q k)) (h6 : Emb A6 (Q k))
    (h7 : Emb A7 (Q k)) (h8 : Emb A8 (Q k)) :
    Emb (Pow A1 × Pow A2 × Pow A3 × Pow A4 × Pow A5 × Pow A6 × Pow A7 × Pow A8) (T (S k)) := by
  obtain ⟨R⟩ := rich_pow (RQ k)
  obtain ⟨c, dc, ci, _⟩ := cls hk
  exact Emb.trans (.prod R h1.pow (.prod R h2.pow (.prod R h3.pow (.prod R h4.pow (.prod R h5.pow
    (.prod R h6.pow (.prod R h7.pow h8.pow))))))) ⟨c, dc, ci⟩
end ExactMac.Internal.Uniform
