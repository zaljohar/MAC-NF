import ExactMac.Typed.Binary
import MacLane

/-!
# The cumulative model over the numbers

Level zero is the type of numbers, read as sets by their binary digits. Each
further level is the power type of the preceding one. An element is
identified with its image one level up, the set of images of its members.
The union of these levels is a model of Mac.
-/

namespace ExactMac.Typed
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
  StrictHomogeneity.CoherentTagged StrictHomogeneity.DefinableMaps
variable [G : Gnd]

/-! ## Levels -/

noncomputable def bundle : ℕ → (T : Type) × Int T
  | 0 => ⟨N, inferInstance⟩
  | n+1 => letI := (bundle n).2; ⟨Pow (bundle n).1, inferInstance⟩
def D (n : ℕ) : Type := (bundle n).1
noncomputable instance (n : ℕ) : Int (D n) := (bundle n).2
def opn {i : ℕ} (x : D (i+1)) : Pow (D i) := x
def cls' {i : ℕ} (x : Pow (D i)) : D (i+1) := x
theorem Df.opn0 {i : ℕ} : Df (opn : D (i+1) → Pow (D i)) := Df.id' (A := Pow (D i))
theorem Df.cls0 {i : ℕ} : Df (cls' : Pow (D i) → D (i+1)) := Df.id' (A := Pow (D i))
@[tfn] theorem Df.opn {i : ℕ} {X : Type} [Int X] {f : X → D (i+1)} (h : Df f) :
    Df fun x => opn (f x) := Df.comp Df.opn0 h
@[tfn] theorem Df.cls' {i : ℕ} {X : Type} [Int X] {f : X → Pow (D i)} (h : Df f) :
    Df fun x => cls' (f x) := Df.comp Df.cls0 h

/-- The members of an element, one level up. -/
noncomputable def ee : (i : ℕ) → {f : D i → Pow (D i) // Df f}
  | 0 => ⟨(bits : N → Pow N), Df.bits0⟩
  | i+1 => ⟨fun s => (opn s).map (fun x => cls' ((ee i).1 x)) (Df.comp Df.cls0 (ee i).2), by dt⟩
noncomputable def e {i : ℕ} (x : D i) : D (i+1) := cls' ((ee i).1 x)
@[tfn] theorem Df.e {i : ℕ} {X : Type} [Int X] {f : X → D i} (h : Df f) : Df fun x => e (f x) :=
  Df.comp (g := fun x : D i => Typed.e x) (Df.comp Df.cls0 (ee i).2) h
theorem e_succ {i : ℕ} (s : D (i+1)) (y : D (i+1)) : opn (e s) y ↔ ∃ x, opn s x ∧ e x = y := Iff.rfl
theorem e_inj : ∀ {i : ℕ} {x y : D i}, e x = e y → x = y
  | 0, _, _, h => bits_inj h
  | i+1, s, t, h => by
    have key : ∀ {s t : D (i+1)}, e s = e t → ∀ x, opn s x → opn t x := by
      intro s t h x hx
      have : opn (e s) (e x) := (e_succ s _).mpr ⟨x, hx, rfl⟩
      rw [h] at this
      obtain ⟨y, hy, k⟩ := (e_succ t _).mp this
      exact e_inj k ▸ hy
    exact Pow.ext (s := opn s) (t := opn t) fun x => ⟨key h x, key h.symm x⟩

noncomputable def up {i k : ℕ} (h : i ≤ k) (x : D i) : D k := Nat.leRecOn h (fun {_} y => e y) x
theorem up_self {i : ℕ} (x : D i) : up (le_refl i) x = x := Nat.leRecOn_self x
theorem up_succ {i k : ℕ} (h : i ≤ k) (x : D i) : up (Nat.le_succ_of_le h) x = e (up h x) :=
  Nat.leRecOn_succ h x
theorem up_trans {i k l : ℕ} (h : i ≤ k) (h' : k ≤ l) (x : D i) : up h' (up h x) = up (h.trans h') x :=
  (Nat.leRecOn_trans h h' x).symm
theorem up_inj {i k : ℕ} (h : i ≤ k) {x y : D i} (q : up h x = up h y) : x = y := by
  induction k, h using Nat.le_induction with
  | base => rwa [up_self, up_self] at q
  | succ k h ih => rw [up_succ h, up_succ h] at q; exact ih (e_inj q)
theorem Df.up0 {i k : ℕ} (h : i ≤ k) : Df (up h) := by
  induction k, h using Nat.le_induction with
  | base => rw [show up (le_refl i) = fun x => x from funext up_self]; exact Df.id'
  | succ k h ih =>
    rw [show up (Nat.le_succ_of_le h) = fun x => Typed.e (up h x) from funext (up_succ h)]
    exact Df.e ih

/-! ## The limit -/

instance rel : Setoid ((i : ℕ) × D i) where
  r a b := ∃ k, ∃ (h : a.1 ≤ k) (h' : b.1 ≤ k), up h a.2 = up h' b.2
  iseqv := by
    refine ⟨fun a => ⟨a.1, le_refl _, le_refl _, rfl⟩, fun ⟨k, h, h', q⟩ => ⟨k, h', h, q.symm⟩, ?_⟩
    rintro a b c ⟨k, h1, h2, q⟩ ⟨l, h3, h4, q'⟩
    refine ⟨max k l, h1.trans (le_max_left _ _), h4.trans (le_max_right _ _), ?_⟩
    rw [← up_trans h1 (le_max_left _ _), q, up_trans, ← up_trans h3 (le_max_right _ _), q', up_trans]
def L : Type := Quotient rel
def j (i : ℕ) (x : D i) : L := Quotient.mk rel ⟨i, x⟩
theorem j_up {i k : ℕ} (h : i ≤ k) (x : D i) : j k (up h x) = j i x :=
  Quotient.sound ⟨k, le_refl _, h, up_self _⟩
theorem j_e {i : ℕ} (x : D i) : j (i+1) (e x) = j i x := by
  have := j_up (Nat.le_succ i) x
  rwa [show up (Nat.le_succ i) x = e x from (up_succ (le_refl i) x).trans (congrArg e (up_self x))] at this
theorem j_inj {i : ℕ} {x y : D i} (h : j i x = j i y) : x = y := by
  obtain ⟨k, h1, h2, q⟩ := Quotient.exact h; exact up_inj h1 q
theorem j_cases (a : L) : ∃ i x, a = j i x := by
  obtain ⟨⟨i, x⟩, h⟩ := Quotient.exists_rep a; exact ⟨i, x, h.symm⟩
/-- Every element comes from every sufficiently high level. -/
theorem j_high (a : L) : ∃ i, ∀ k, i ≤ k → ∃ x, a = j k x := by
  obtain ⟨i, x, rfl⟩ := j_cases a; exact ⟨i, fun k h => ⟨up h x, (j_up h x).symm⟩⟩

def Me (a b : L) : Prop := ∃ i, ∃ (B : D (i+1)) (x : D i), b = j (i+1) B ∧ opn B x ∧ a = j i x

theorem ext_step {i k : ℕ} (h : i ≤ k) (B : D (i+1)) (a : L) :
    (∃ x, opn (up (Nat.succ_le_succ h) B) x ∧ a = j k x) ↔ ∃ x, opn B x ∧ a = j i x := by
  induction k, h using Nat.le_induction with
  | base => rw [up_self]
  | succ k h ih =>
    rw [← ih, up_succ (Nat.succ_le_succ h)]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := (e_succ _ _).mp hy
      exact ⟨x, hx, j_e x⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨e x, (e_succ _ _).mpr ⟨x, hx, rfl⟩, (j_e x).symm⟩

theorem me_set {i : ℕ} (B : D (i+1)) (a : L) : Me a (j (i+1) B) ↔ ∃ x, opn B x ∧ a = j i x := by
  constructor
  · rintro ⟨k, C, x, q, hx, rfl⟩
    have h1 := le_max_left i k; have h2 := le_max_right i k
    have : up (Nat.succ_le_succ h1) B = up (Nat.succ_le_succ h2) C :=
      j_inj ((j_up _ _).trans (q.trans (j_up _ _).symm))
    rw [← ext_step h1, this, ext_step h2]; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨i, B, x, rfl, hx, rfl⟩
theorem me_set' {i : ℕ} (B : Pow (D i)) (a : L) : Me a (j (i+1) (cls' B)) ↔ ∃ x, B x ∧ a = j i x :=
  me_set _ _
theorem me_el {i : ℕ} (x : D i) (B : D (i+1)) : Me (j i x) (j (i+1) B) ↔ opn B x :=
  (me_set B _).trans ⟨fun ⟨_, h, q⟩ => j_inj q ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem me_same {i : ℕ} (x : D i) (a : L) : Me a (j i x) ↔ ∃ y, opn (e x) y ∧ a = j i y := by
  rw [← j_e x]; exact me_set _ _
theorem me_pt {i : ℕ} (x y : D i) : Me (j i x) (j i y) ↔ opn (e y) x := by
  rw [← j_e y]; exact me_el _ _

/-- The part of any element inside one level is internal. -/
theorem trace (b : L) (i : ℕ) : Dp fun x : D i => Me (j i x) b := by
  obtain ⟨m, h⟩ := j_high b
  obtain ⟨B, rfl⟩ := h (max i m + 1) (by omega)
  have := Df.up0 (le_max_left i m)
  refine Dp.congr (P := fun x : D i => opn B (up (le_max_left i m) x)) (by dt) fun x => ?_
  rw [← j_up (le_max_left i m) x]; exact me_el _ _

/-- A set all of whose members come from level i is an element of level i+1. -/
theorem collect (b : L) (i : ℕ) (h : ∀ a, Me a b → ∃ x, a = j i x) (hx : ∀ {a b : L},
    (∀ u, Me u a ↔ Me u b) → a = b) : b = j (i+1) (cls' ⟨fun x => Me (j i x) b, trace b i⟩) := by
  refine hx fun u => ?_
  rw [me_set']
  constructor
  · intro k; obtain ⟨x, rfl⟩ := h u k; exact ⟨x, k, rfl⟩
  · rintro ⟨x, k, rfl⟩; exact k

theorem ext {a b : L} (h : ∀ u, Me u a ↔ Me u b) : a = b := by
  obtain ⟨m, hm⟩ := j_high a; obtain ⟨l, hl⟩ := j_high b
  obtain ⟨A, rfl⟩ := hm (max m l + 1) (by omega)
  obtain ⟨B, rfl⟩ := hl (max m l + 1) (by omega)
  exact congrArg _ (Pow.ext (s := opn A) (t := opn B) fun x => by rw [← me_el, ← me_el, h])

/-! ## The axioms other than Rank -/

/-- The set of all elements of level i. -/
noncomputable def R (i : ℕ) : L := j (i+1) (cls' (Un (D i)))
theorem me_R {i : ℕ} {a : L} : Me a (R i) ↔ ∃ x, a = j i x :=
  (me_set' _ _).trans ⟨fun ⟨x, _, q⟩ => ⟨x, q⟩, fun ⟨x, q⟩ => ⟨x, trivial, q⟩⟩
theorem R_trans (i : ℕ) : IsTransitive Me (R i) := by
  intro z hz a ha
  obtain ⟨x, rfl⟩ := me_R.mp hz
  obtain ⟨y, _, rfl⟩ := (me_same x a).mp ha
  exact me_R.mpr ⟨y, rfl⟩
theorem in_R (a : L) : ∃ i, Included Me a (R i) := by
  obtain ⟨m, h⟩ := j_high a
  obtain ⟨B, rfl⟩ := h (m+1) (by omega)
  exact ⟨m, fun u k => by obtain ⟨x, _, q⟩ := (me_set B u).mp k; exact me_R.mpr ⟨x, q⟩⟩

theorem emp : ∀ x, ¬ Me x (j 0 zero) := by
  intro a h
  obtain ⟨y, k, _⟩ := (me_same (i := 0) zero a).mp h
  have k : bits zero y := k
  rw [bits_zero] at k; exact k

theorem pairs : HasPairs Me := by
  intro a b
  obtain ⟨m, hm⟩ := j_high a; obtain ⟨l, hl⟩ := j_high b
  obtain ⟨x, rfl⟩ := hm (max m l) (le_max_left _ _)
  obtain ⟨y, rfl⟩ := hl (max m l) (le_max_right _ _)
  refine ⟨j _ (cls' ⟨fun z => z = x ∨ z = y, by dt⟩), fun u => (me_set' _ _).trans ?_⟩
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, .inl rfl, rfl⟩
    · exact ⟨y, .inr rfl, rfl⟩

theorem unions : HasUnions Me := by
  intro a
  obtain ⟨m, hm⟩ := j_high a
  obtain ⟨A, rfl⟩ := hm (m+2) (by omega)
  refine ⟨j (m+1) (cls' ⟨fun x => ∃ B, opn A B ∧ opn B x, by dt⟩), fun u => (me_set' _ _).trans ?_⟩
  constructor
  · rintro ⟨x, ⟨B, h, k⟩, rfl⟩; exact ⟨j _ B, (me_el _ _).mpr h, (me_el _ _).mpr k⟩
  · rintro ⟨v, h, k⟩
    obtain ⟨B, h1, rfl⟩ := (me_set _ _).mp h
    obtain ⟨x, k1, rfl⟩ := (me_set _ _).mp k
    exact ⟨x, ⟨B, h1, k1⟩, rfl⟩

theorem powers : HasPowerSets Me := by
  intro a
  obtain ⟨m, hm⟩ := j_high a
  obtain ⟨A, rfl⟩ := hm (m+1) (by omega)
  refine ⟨j (m+2) (cls' ⟨fun B => ∀ x, opn B x → opn A x, by dt⟩), fun u => (me_set' _ _).trans ?_⟩
  constructor
  · rintro ⟨B, h, rfl⟩ v k
    obtain ⟨x, k1, rfl⟩ := (me_set _ _).mp k
    exact (me_el _ _).mpr (h x k1)
  · intro h
    have q := collect u m (fun v k => by
      obtain ⟨x, _, q⟩ := (me_set _ _).mp (h v k); exact ⟨x, q⟩) ext
    exact ⟨cls' ⟨fun x => Me (j m x) u, trace u m⟩, fun x k => (me_el _ _).mp (h _ k), q⟩

theorem infinity : ∃ a, (∃ e, (∀ x, ¬ Me x e) ∧ Me e a) ∧
    ∀ x, Me x a → ∃ y, Me y a ∧ Successor Me x y := by
  refine ⟨R 0, ⟨_, emp, me_R.mpr ⟨_, rfl⟩⟩, fun a ha => ?_⟩
  obtain ⟨v, rfl⟩ := me_R.mp ha
  change N at v
  obtain ⟨w, hw⟩ := bits_onto (t := (bits v).ins v) (k := S v) (by
    rintro x (rfl | h)
    · exact .refl _
    · exact (bits_lt v x h).succ)
  refine ⟨j 0 w, me_R.mpr ⟨_, rfl⟩, fun z => (me_same (i := 0) w z).trans ?_⟩
  have q : ∀ y : N, opn (e (i := 0) w) y ↔ y = v ∨ opn (e (i := 0) v) y := fun y => by
    change bits w y ↔ y = v ∨ bits v y
    rw [hw]; exact Iff.rfl
  rw [me_same (i := 0) v z]
  constructor
  · rintro ⟨y, h, rfl⟩
    rcases (q y).mp h with rfl | h
    · exact .inr rfl
    · exact .inl ⟨y, h, rfl⟩
  · rintro (⟨y, h, rfl⟩ | rfl)
    · exact ⟨y, (q y).mpr (.inr h), rfl⟩
    · exact ⟨v, (q v).mpr (.inl rfl), rfl⟩

theorem foundation (a : L) (h : ∃ x, Me x a) : ∃ y, Me y a ∧ ∀ z, Me z y → ¬ Me z a := by
  classical
  have h : ∃ i, ∃ x : D i, Me (j i x) a := by
    obtain ⟨u, hu⟩ := h; obtain ⟨i, x, rfl⟩ := j_cases u; exact ⟨i, x, hu⟩
  obtain ⟨x, hx⟩ := Nat.find_spec h
  have low := fun {m} => Nat.find_min (H := h) (m := m)
  generalize Nat.find h = i at x hx low
  cases i with
  | zero =>
    obtain ⟨m, hm, k⟩ := least (trace a 0) (n := x) hx
    refine ⟨_, hm, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (me_same (i := 0) m z).mp hz
    exact k y (bits_lt m y hy)
  | succ i =>
    refine ⟨_, hx, fun z hz hz' => ?_⟩
    obtain ⟨y, _, rfl⟩ := (me_set x z).mp hz
    exact low (Nat.lt_succ_self i) ⟨y, hz'⟩

theorem not_self (a : L) : ¬ Me a a := by
  intro h
  obtain ⟨p, hp⟩ := pairs a a
  have hp : ∀ x, Me x p ↔ x = a := fun x => (hp x).trans or_self_iff
  obtain ⟨y, hy, k⟩ := foundation p ⟨a, (hp a).mpr rfl⟩
  obtain rfl := (hp y).mp hy
  exact k _ h hy

/-- Bounded formulas define internal predicates on each level. -/
theorem bounded {n : ℕ} {φ : Fml Empty n} (h : Delta0 φ) (i : ℕ) :
    ∀ {X : Type} [Int X] (f : Fin n → X → D i), (∀ k, Df (f k)) →
      Dp fun x => φ.eval Me Empty.elim fun k => j i (f k x) := by
  induction h with
  | bot => intro X _ f hf; exact Dp.const False
  | equal a b =>
    intro X _ f hf
    cases a with
    | constant c => exact c.elim
    | var a => cases b with
      | constant c => exact c.elim
      | var b => exact (Dp.eq (hf a) (hf b)).congr fun x => ⟨j_inj, congrArg (j i)⟩
  | mem a b =>
    intro X _ f hf
    cases a with
    | constant c => exact c.elim
    | var a => cases b with
      | constant c => exact c.elim
      | var b =>
        have h1 := hf a; have h2 := hf b
        exact Dp.congr (P := fun x => opn (e (f b x)) (f a x)) (by dt) fun x => me_pt _ _
  | imp _ _ h k => intro X _ f hf; exact (h f hf).imp (k f hf)
  | @ball n a p _ ih =>
    intro X _ f hf
    cases a with
    | constant c => exact c.elim
    | var b =>
      have h2 := hf b
      have k := ih (X := X × D i) (Fin.snoc (α := fun _ => X × D i → D i)
        (fun k p => f k p.1) fun p => p.2) (by
          refine Fin.lastCases ?_ fun k => ?_
          · rw [Fin.snoc_last]; exact Df.snd0
          · rw [Fin.snoc_castSucc]; exact (hf k).comp Df.fst0)
      have h3 : Dp fun p : X × D i => opn (e (f b p.1)) p.2 := by dt
      refine Dp.congr (Dp.all (P := fun x z => opn (e (f b x)) z → p.eval Me Empty.elim fun k =>
        j i ((Fin.snoc (α := fun _ => X × D i → D i) (fun k p => f k p.1) fun p => p.2) k (x, z)))
        (h3.imp k)) fun x => ?_
      have env : ∀ z, (fun k => j i ((Fin.snoc (α := fun _ => X × D i → D i)
          (fun k p => f k p.1) fun p => p.2) k (x, z))) =
          Fin.snoc (α := fun _ => L) (fun k => j i (f k x)) (j i z) := by
        intro z; funext k
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp
        · simp
      constructor
      · intro h z hz
        have := h (j i z) (by
          simpa [Fml.eval, Atom.eval, Atom.rename] using (me_pt z (f b x)).mpr hz)
        rw [env]; exact this
      · intro h u hu
        have hu : Me u (j i (f b x)) := by simpa [Fml.eval, Atom.eval, Atom.rename] using hu
        obtain ⟨z, hz, rfl⟩ := (me_same _ _).mp hu
        have := h z hz
        rw [env] at this; exact this

theorem separation : BoundedSeparation Me := by
  intro n φ d a v
  choose m hm using fun k => j_high (v k)
  obtain ⟨l, hl⟩ := j_high a
  let i := max l (Finset.univ.sup m)
  have mi : ∀ k, m k ≤ i := fun k => (Finset.le_sup (f := m) (Finset.mem_univ k)).trans (le_max_right _ _)
  obtain ⟨A, rfl⟩ := hl (i+1) ((le_max_left _ _).trans (Nat.le_succ _))
  choose w hw using fun k => hm k i (mi k)
  have k := bounded d i (X := D i) (Fin.snoc (α := fun _ => D i → D i) (fun k _ => w k) fun x => x) (by
    refine Fin.lastCases ?_ fun k => ?_
    · rw [Fin.snoc_last]; exact Df.id'
    · rw [Fin.snoc_castSucc]; exact Df.const _)
  have env : ∀ x, (fun k => j i ((Fin.snoc (α := fun _ => D i → D i) (fun k _ => w k) fun x => x) k x)) =
      Fin.snoc (α := fun _ => L) v (j i x) := by
    intro x; funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp
    · simp [hw k]
  have k : Dp fun x => φ.eval Me Empty.elim (Fin.snoc (α := fun _ => L) v (j i x)) :=
    k.congr fun x => by rw [env]
  refine ⟨j (i+1) (cls' ⟨fun x => opn A x ∧ φ.eval Me Empty.elim (Fin.snoc (α := fun _ => L) v (j i x)),
    Dp.and (by dt) k⟩), fun u => (me_set' _ _).trans ?_⟩
  constructor
  · rintro ⟨x, ⟨h, h'⟩, rfl⟩; exact ⟨(me_el _ _).mpr h, h'⟩
  · rintro ⟨h, h'⟩
    obtain ⟨x, h1, rfl⟩ := (me_set _ _).mp h
    exact ⟨x, ⟨h1, h'⟩, rfl⟩
end ExactMac.Typed
