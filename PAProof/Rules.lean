import PAProof.Lists

/-!
# Finite rule systems

A rule system is a finite list of rules. Each rule has a conclusion, premises
and conditions a < b. An object is derivable if it is the last entry of a
finite sequence, each entry of which follows by a rule from earlier entries.
`derF` writes this out as one explicit formula of the language of PA.
-/

namespace PAProof
open FirstOrder Language
open BoffaF.Obstruction
open BoffaF.Obstruction.PA (lang)

/-- Expressions: a variable, a numeral, a pair, or successor. -/
inductive Ex where
  | v (i : ℕ)
  | n (k : ℕ)
  | p (a b : Ex)
  | s (a : Ex)
  deriving DecidableEq

structure Rl where
  head : Ex
  prem : List Ex := []
  less : List (Ex × Ex) := []

/-! ## The explicit formula -/

abbrev T := lang.Term ℕ
abbrev Fo := lang.Formula ℕ
def tn : ℕ → T
  | 0 => PA.z
  | k+1 => PA.s (tn k)
/-- (x+y)²+x+1 -/
def tp (x y : T) : T := PA.plus (PA.plus (PA.times (PA.plus x y) (PA.plus x y)) x) (tn 1)
/-- Rule variables are the registers 8, 9, ..., 17. -/
def Ex.t : Ex → T
  | .v i => .var (i + 8)
  | .n k => tn k
  | .p a b => tp a.t b.t
  | .s a => PA.s a.t
def fEx (i : ℕ) (φ : Fo) : Fo :=
  (BoundedFormula.relabel (n := 1) (k := 0) (fun j : ℕ => if j = i then .inr 0 else .inl j) φ).ex
def fAll (i : ℕ) (φ : Fo) : Fo := (fEx i φ.not).not
def fLt (x y : T) : Fo := fEx 7 ((PA.plus x (PA.s (.var 7))).equal y)
/-- a = q((i+1)b+1) + x for some q, and x < (i+1)b+1. -/
def fRm (a b i x : T) : Fo :=
  let m := PA.plus (PA.times (PA.plus i (tn 1)) b) (tn 1)
  fLt x m ⊓ fEx 6 (a.equal (PA.plus (PA.times (.var 6) m) x))
def fAnds : List Fo → Fo
  | [] => (tn 0).equal (tn 0)
  | φ :: l => φ ⊓ fAnds l
def fOrs : List Fo → Fo
  | [] => ((tn 0).equal (tn 0)).not
  | φ :: l => φ ⊔ fOrs l
def fExs : ℕ → ℕ → Fo → Fo
  | _, 0, φ => φ
  | i, k+1, φ => fEx i (fExs (i+1) k φ)
/-- Line 4 of the sequence (1,2) follows by the rule from earlier lines. -/
def Rl.f (r : Rl) : Fo := fExs 8 10 (fRm (.var 1) (.var 2) (.var 4) r.head.t ⊓
  (fAnds (r.prem.map fun p => fEx 5 (fLt (.var 5) (.var 4) ⊓ fRm (.var 1) (.var 2) (.var 5) p.t)) ⊓
    fAnds (r.less.map fun g => fLt g.1.t g.2.t)))
/-- The closed term g is derivable. -/
def derF (R : List Rl) (g : T) : Fo := fEx 1 (fEx 2 (fEx 3 (fRm (.var 1) (.var 2) (.var 3) g ⊓
  fAll 4 (fLt (.var 4) (PA.s (.var 3)) ⟹ fOrs (R.map Rl.f)))))
/-- The sentence with all registers set to one universally quantified number. -/
def sent (φ : Fo) : lang.Sentence :=
  (BoundedFormula.relabel (n := 1) (k := 0) (fun _ : ℕ => (.inr 0 : Empty ⊕ Fin 1)) φ).all

/-! ## Meaning in a model -/
section
variable [G : Gnd]
def nm : ℕ → N
  | 0 => 0
  | k+1 => nm k + 1
theorem r_tn (v : ℕ → N) (k : ℕ) : (tn k).realize v = nm k := by
  induction k with
  | zero => exact r_z v
  | succ k ih => rw [tn, r_s, ih, S_eq]; rfl
theorem nm_one : nm 1 = 1 := zero_add 1
theorem r_tp (v : ℕ → N) (x y : T) : (tp x y).realize v = pr (x.realize v) (y.realize v) := by
  simp only [tp, r_plus, r_times, r_tn, nm_one]; rfl
/-- Value with rule variables given by w. -/
def Ex.val (w : ℕ → N) : Ex → N
  | .v i => w i
  | .n k => nm k
  | .p a b => pr (a.val w) (b.val w)
  | .s a => a.val w + 1
theorem Ex.r_t (v : ℕ → N) (e : Ex) : e.t.realize v = e.val fun i => v (i + 8) := by
  induction e with
  | v i => rfl
  | n k => exact r_tn v k
  | p a b ha hb => rw [Ex.t, r_tp, ha, hb]; rfl
  | s a h => rw [Ex.t, r_s, h, S_eq]; rfl
theorem r_ex (i : ℕ) (φ : Fo) (v : ℕ → N) :
    (fEx i φ).Realize v ↔ ∃ x, φ.Realize (Function.update v i x) := by
  unfold fEx Formula.Realize
  rw [BoundedFormula.realize_ex]
  refine exists_congr fun x => BoundedFormula.realize_relabel.trans ?_
  refine iff_of_eq (congrArg₂ _ (funext fun j => ?_) (Subsingleton.elim _ _))
  by_cases e : j = i
  · subst e; simp [Fin.snoc]
  · simp [e]
theorem r_all (i : ℕ) (φ : Fo) (v : ℕ → N) :
    (fAll i φ).Realize v ↔ ∀ x, φ.Realize (Function.update v i x) := by
  unfold fAll; rw [Formula.realize_not, r_ex]; simp only [Formula.realize_not]; push_neg; rfl
theorem r_lt (x y : T) (v : ℕ → N) (hx : ∀ d, x.realize (Function.update v 7 d) = x.realize v)
    (hy : ∀ d, y.realize (Function.update v 7 d) = y.realize v) :
    (fLt x y).Realize v ↔ x.realize v < y.realize v := by
  unfold fLt
  rw [r_ex, lt_iff, le_def]
  refine exists_congr fun d => ?_
  rw [Formula.realize_equal, r_plus, r_s, hx, hy, S_eq, Term.realize_var, Function.update_self]
  rw [show x.realize v + (d + 1) = x.realize v + 1 + d by ring]
theorem r_rm (a b i x : T) (v : ℕ → N)
    (h6 : ∀ t ∈ [a, b, i, x], ∀ d, t.realize (Function.update v 6 d) = t.realize v)
    (h7 : ∀ t ∈ [a, b, i, x], ∀ d, t.realize (Function.update v 7 d) = t.realize v) :
    (fRm a b i x).Realize v ↔ Rm (a.realize v) (md (b.realize v) (i.realize v)) (x.realize v) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h6 h7
  obtain ⟨a6, b6, i6, x6⟩ := h6; obtain ⟨a7, b7, i7, x7⟩ := h7
  unfold fRm Rm
  rw [Formula.realize_inf, r_lt _ _ _ x7 (fun d => by simp only [r_plus, r_times, r_tn, i7, b7]), r_ex]
  simp only [r_plus, r_times, r_tn, nm_one, Formula.realize_equal, a6, b6, i6, x6, Term.realize_var,
    Function.update_self]; rfl
theorem r_ands (l : List Fo) (v : ℕ → N) : (fAnds l).Realize v ↔ ∀ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [fAnds, Formula.realize_equal]
  | cons a l ih => rw [fAnds, Formula.realize_inf, ih]; simp
theorem r_ors (l : List Fo) (v : ℕ → N) : (fOrs l).Realize v ↔ ∃ φ ∈ l, φ.Realize v := by
  induction l with
  | nil => simp [fOrs, Formula.realize_equal, Formula.realize_not]
  | cons a l ih => rw [fOrs, Formula.realize_sup, ih]; simp
theorem r_exs (φ : Fo) (k : ℕ) : ∀ (i : ℕ) (v : ℕ → N), (fExs i k φ).Realize v ↔
    ∃ w : ℕ → N, φ.Realize fun j => if i ≤ j ∧ j < i + k then w (j - i) else v j := by
  have cg : ∀ {v v' : ℕ → N}, (∀ j, v j = v' j) → φ.Realize v → φ.Realize v' :=
    fun h k => (funext h : _ = _) ▸ k
  induction k with
  | zero =>
    intro i v
    exact ⟨fun h => ⟨fun _ => 0, cg (fun j => (if_neg (by omega)).symm) h⟩,
      fun ⟨w, h⟩ => cg (fun j => if_neg (by omega)) h⟩
  | succ k ih =>
    intro i v
    rw [fExs, r_ex]
    constructor
    · rintro ⟨x, h⟩
      obtain ⟨w, h⟩ := (ih _ _).mp h
      refine ⟨fun j => if j = 0 then x else w (j-1), cg (fun j => ?_) h⟩
      by_cases e : j = i
      · subst e; simp
      · by_cases c : i + 1 ≤ j ∧ j < i + 1 + k
        · rw [if_pos c, if_pos (show i ≤ j ∧ j < i + (k+1) by omega)]
          simp only [show j - i ≠ 0 by omega, if_false]; congr 1
        · rw [if_neg c, if_neg (by omega), Function.update_of_ne e]
    · rintro ⟨w, h⟩
      refine ⟨w 0, (ih _ _).mpr ⟨fun j => w (j+1), cg (fun j => ?_) h⟩⟩
      by_cases e : j = i
      · subst e; simp
      · by_cases c : i + 1 ≤ j ∧ j < i + 1 + k
        · rw [if_pos c, if_pos (show i ≤ j ∧ j < i + (k+1) by omega)]
          show w _ = w _; congr 1; omega
        · rw [if_neg c, if_neg (by omega), Function.update_of_ne e]
theorem r_sent (φ : Fo) (P : Prop) (h : ∀ v : ℕ → N, φ.Realize v ↔ P) : N ⊨ sent φ ↔ P := by
  unfold sent Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  have : ∀ x : N, (BoundedFormula.relabel (n := 1) (k := 0) (fun _ : ℕ => (.inr 0 : Empty ⊕ Fin 1)) φ).Realize
      default (Fin.snoc default x) ↔ P := fun x => by
    refine BoundedFormula.realize_relabel.trans (Iff.trans ?_ (h fun _ => x))
    exact iff_of_eq (congrArg₂ _ (funext fun j => by simp [Fin.snoc]) (Subsingleton.elim _ _))
  exact ⟨fun k => (this 0).mp (k 0), fun k x => (this x).mpr k⟩

/-! ## Derivability with a base set -/

/-- x is in the base B, or follows by a rule from things in prev. -/
def Fire (B : N → Prop) (R : List Rl) (prev : N → Prop) (x : N) : Prop :=
  B x ∨ ∃ r ∈ R, ∃ w : ℕ → N, r.head.val w = x ∧ (∀ p ∈ r.prem, prev (p.val w)) ∧
    ∀ g ∈ r.less, g.1.val w < g.2.val w
def Der (B : N → Prop) (R : List Rl) (x : N) : Prop :=
  ∃ s n, get s n = x ∧ ∀ i ≤ n, Fire B R (fun y => ∃ j < i, get s j = y) (get s i)

def Ex.vars : Ex → List ℕ
  | .v i => [i]
  | .n _ => []
  | .p a b => a.vars ++ b.vars
  | .s a => a.vars
def Rl.ok (r : Rl) : Bool := (r.head.vars ++ r.prem.flatMap Ex.vars ++
  r.less.flatMap fun g => g.1.vars ++ g.2.vars).all (· < 10)
theorem Ex.val_congr {w w' : ℕ → N} (e : Ex) (h : ∀ i ∈ e.vars, w i = w' i) : e.val w = e.val w' := by
  induction e with
  | v i => exact h i (by simp [Ex.vars])
  | n k => rfl
  | p a b ha hb => simp only [Ex.val]; rw [ha fun i hi => h i (by simp [Ex.vars, hi]), hb fun i hi => h i (by simp [Ex.vars, hi])]
  | s a ha => simp only [Ex.val]; rw [ha h]


theorem nm_lt : ∀ {i j : ℕ}, i < j → nm i < nm j
  | _, 0, h => by omega
  | i, j+1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact (nm_lt h).trans (lt_succ.mpr le_rfl)
    · exact lt_succ.mpr le_rfl
/-- Finitely many values are coded by one number. -/
theorem pack (w : ℕ → N) (k : ℕ) : ∃ W, ∀ i < k, get W (nm i) = w i := by
  induction k with
  | zero => exact ⟨0, fun i h => absurd h (Nat.not_lt_zero i)⟩
  | succ k ih =>
    obtain ⟨W, h⟩ := ih
    refine ⟨ext W (nm k) (w k), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l | rfl
    · rw [ext_lt (nm_lt l), h i l]
    · exact ext_top _ _ _
/-- The rule variables read from one number. -/
noncomputable def un (W : N) : ℕ → N := fun i => get W (nm i)
theorem Rl.pack {r : Rl} (h : r.ok = true) (w : ℕ → N) : ∃ W, r.head.val (un W) = r.head.val w ∧
    (∀ p ∈ r.prem, p.val (un W) = p.val w) ∧
    ∀ g ∈ r.less, g.1.val (un W) = g.1.val w ∧ g.2.val (un W) = g.2.val w := by
  obtain ⟨W, hW⟩ := PAProof.pack w 10
  simp only [Rl.ok, List.all_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_append] at h
  exact ⟨W, Ex.val_congr _ fun i hi => hW i (h.1.1 i hi),
    fun p hp => Ex.val_congr _ fun i hi => hW i (h.1.2 i ⟨p, hp, hi⟩),
    fun g hg => ⟨Ex.val_congr _ fun i hi => hW i (h.2 i ⟨g, hg, .inl hi⟩),
      Ex.val_congr _ fun i hi => hW i (h.2 i ⟨g, hg, .inr hi⟩)⟩⟩

section
variable {X : Type} [Cd X]
theorem Df.val {f : X → N} (hf : Df f) (e : Ex) : Df fun x => e.val (un (f x)) := by
  induction e with
  | v i => unfold Ex.val un; pdf
  | n k => exact .const _
  | p a b ha hb => exact Df.pr' ha hb
  | s a h => exact h.add (.const 1)
theorem Dp.ball {ι : Type} (l : List ι) {P : ι → X → Prop} (h : ∀ i, Dp (P i)) : Dp fun x => ∀ i ∈ l, P i x := by
  induction l with
  | nil => exact (Dp.const True).congr fun x => by simp
  | cons a l ih => exact ((h a).and ih).congr fun x => by simp
theorem Dp.bex {ι : Type} (l : List ι) {P : ι → X → Prop} (h : ∀ i, Dp (P i)) : Dp fun x => ∃ i ∈ l, P i x := by
  induction l with
  | nil => exact (Dp.const False).congr fun x => by simp
  | cons a l ih => exact ((h a).or ih).congr fun x => by simp
theorem Dp.fire {B : X → N → Prop} {R : List Rl} (ok : ∀ r ∈ R, r.ok = true)
    (hB : Dp fun p : X × N => B p.1 p.2)
    {prev : X → N → Prop} (hp : Dp fun p : X × N => prev p.1 p.2) {f : X → N} (hf : Df f) :
    Dp fun x => Fire (B x) R (prev x) (f x) := by
  have : Dp fun x => B x (f x) ∨ ∃ r ∈ R, ∃ W, r.head.val (un W) = f x ∧ (∀ p ∈ r.prem, prev x (p.val (un W))) ∧
      ∀ g ∈ r.less, g.1.val (un W) < g.2.val (un W) := by
    refine (hB.comp (Df.id'.pair hf)).or (Dp.bex _ fun r => Dp.ex (P := fun x W => _) ?_)
    have := fun e => Df.val (X := X × N) (f := fun p => p.2) (by pdf) e
    refine .and (.eq (this _) (hf.comp Df.fst0)) (.and (Dp.ball _ fun p => ?_) (Dp.ball _ fun g => ?_))
    · exact hp.comp ((Df.fst0).pair (this p))
    · exact .lt (this _) (this _)
  refine this.congr fun x => or_congr Iff.rfl (exists_congr fun r => and_congr_right fun hr => ?_)
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    obtain ⟨W, k1, k2, k3⟩ := Rl.pack (ok r hr) w
    exact ⟨W, k1.trans h1, fun p hp => (k2 p hp).symm ▸ h2 p hp, fun g hg => by
      rw [(k3 g hg).1, (k3 g hg).2]; exact h3 g hg⟩
  · rintro ⟨W, h⟩; exact ⟨_, h⟩
end

variable {B : N → Prop} {R : List Rl}
theorem Fire.mono {B' : N → Prop} {p q : N → Prop} {x : N} (hB : ∀ y, B y → B' y) (h : ∀ y, p y → q y)
    (k : Fire B R p x) : Fire B' R q x :=
  k.imp (hB x) fun ⟨r, hr, w, a, b, c⟩ => ⟨r, hr, w, a, fun y hy => h _ (b y hy), c⟩
theorem Dp.der' {Y : Type} [Cd Y] {B : Y → N → Prop} (ok : ∀ r ∈ R, r.ok = true)
    (hB : Dp fun p : Y × N => B p.1 p.2) : Dp fun p : Y × N => Der (B p.1) R p.2 := by
  unfold Der
  have := Dp.fire (X := Y × (N × N)) (B := fun x => B x.1) (R := R) ok (by pdf)
    (prev := fun x y => ∃ j < x.2.2, get x.2.1 j = y) (f := fun x => get x.2.1 x.2.2) (by pdf) (by pdf)
  refine Dp.ex (P := fun (x : Y × N) s => ∃ n, _) (Dp.ex (P := fun (x : (Y × N) × N) n => _) (.and (by pdf) ?_))
  refine Dp.all (P := fun (x : ((Y × N) × N) × N) i => i ≤ x.2 → _) (.imp (by pdf) ?_)
  exact this.comp (f := fun x : (((Y × N) × N) × N) × N => (x.1.1.1.1, (x.1.1.2, x.2))) (by pdf)
theorem Dp.der (ok : ∀ r ∈ R, r.ok = true) (hB : Dp B) : Dp (Der B R) :=
  (Dp.der' (Y := N) (B := fun _ => B) ok (by pdf)).slice 0

/-- Induction on derivations. -/
theorem Der.ind {P : N → Prop} (hP : Dp P) (h : ∀ x, Fire B R P x → P x) {x : N} (d : Der B R x) : P x := by
  obtain ⟨s, n, rfl, d⟩ := d
  refine sind (P := fun i => i ≤ n → P (get s i)) (by pdf) (fun i ih hi => h _ ((d i hi).mono (fun _ => id) ?_)) n le_rfl
  rintro _ ⟨j, hj, rfl⟩
  exact ih j hj (hj.le.trans hi)

/-- Truncated subtraction. -/
noncomputable def sb (a b : N) : N := mu fun d => a ≤ b + d
theorem sb_ex (a b : N) : ∃ d, a ≤ b + d := ⟨a, ⟨b, by ring⟩⟩
theorem Df.sb0 : Df fun p : N × N => sb p.1 p.2 :=
  Df.mu (P := fun (p : N × N) d => p.1 ≤ p.2 + d) (by pdf) fun _ => sb_ex _ _
theorem sb_add (b d : N) : sb (b + d) b = d := by
  have := mu_spec (P := fun e => b + d ≤ b + e) (by pdf) (n := d) le_rfl
  exact le_antisymm (this.2 d le_rfl) (le_of_add_le_add_left this.1)

def Val (B : N → Prop) (R : List Rl) (s n : N) : Prop :=
  ∀ i < n, Fire B R (fun y => ∃ j < i, get s j = y) (get s i)
theorem Val.join {s n t m : N} (h : Val B R s n) (k : Val B R t m) :
    ∃ u, Val B R u (n + m) ∧ (∀ i < n, get u i = get s i) ∧ ∀ i < m, get u (n + i) = get t i := by
  classical
  obtain ⟨u, hu⟩ := code_ex (f := fun i => if i < n then get s i else get t (sb i n))
    (by pdf [Df.sb0]) (n + m)
  have h1 : ∀ i < n, get u i = get s i := fun i hi => by
    rw [hu i (lt_of_lt_of_le hi ⟨m, rfl⟩), if_pos hi]
  have h2 : ∀ i < m, get u (n + i) = get t i := fun i hi => by
    rw [hu _ (add_lt_add_of_le_of_lt le_rfl hi), if_neg (not_lt.mpr (le_def.mpr ⟨i, rfl⟩)), sb_add]
  refine ⟨u, fun i hi => ?_, h1, h2⟩
  rcases lt_or_ge i n with l | l
  · rw [h1 i l]
    exact (h i l).mono (fun _ => id) fun y ⟨j, hj, e⟩ => ⟨j, hj, by rw [h1 j (hj.trans l), e]⟩
  · obtain ⟨d, rfl⟩ := l
    have hd : d < m := lt_of_add_lt_add_left hi
    rw [h2 d hd]
    exact (k d hd).mono (fun _ => id) fun y ⟨j, hj, e⟩ =>
      ⟨n + j, add_lt_add_of_le_of_lt le_rfl hj, by rw [h2 j (hj.trans hd), e]⟩
theorem Der.val {x : N} (h : Der B R x) : ∃ s n, Val B R s n ∧ ∃ j < n, get s j = x := by
  obtain ⟨s, n, e, h⟩ := h
  exact ⟨s, n+1, fun i hi => h i (lt_succ.mp hi), n, lt_succ.mpr le_rfl, e⟩
theorem Der.many (l : List N) (h : ∀ x ∈ l, Der B R x) :
    ∃ s n, Val B R s n ∧ ∀ x ∈ l, ∃ j < n, get s j = x := by
  induction l with
  | nil => exact ⟨0, 0, fun i h => absurd h (not_lt.mpr (zero_le' i)), by simp⟩
  | cons a l ih =>
    obtain ⟨s, n, h1, h2⟩ := ih fun x hx => h x (by simp [hx])
    obtain ⟨t, m, k1, j, k2, k3⟩ := (h a (by simp)).val
    obtain ⟨u, u1, u2, u3⟩ := h1.join k1
    refine ⟨u, n + m, u1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨n + j, add_lt_add_of_le_of_lt le_rfl k2, by rw [u3 j k2, k3]⟩
    · obtain ⟨j, a1, a2⟩ := h2 x hx
      exact ⟨j, lt_of_lt_of_le a1 ⟨m, rfl⟩, by rw [u2 j a1, a2]⟩
/-- What follows by a rule from derivable things is derivable. -/
theorem Der.mk {x : N} (h : Fire B R (Der B R) x) : Der B R x := by
  have : ∃ s n, Val B R s n ∧ Fire B R (fun y => ∃ j < n, get s j = y) x := by
    rcases h with h | ⟨r, hr, w, e, hp, hg⟩
    · exact ⟨0, 0, fun i h => absurd h (not_lt.mpr (zero_le' i)), .inl h⟩
    · obtain ⟨s, n, k1, k2⟩ := Der.many (r.prem.map (·.val w)) (by simpa using hp)
      exact ⟨s, n, k1, .inr ⟨r, hr, w, e, by simpa using k2, hg⟩⟩
  obtain ⟨s, n, h1, h2⟩ := this
  refine ⟨ext s n x, n, ext_top _ _ _, fun i hi => ?_⟩
  rcases hi.lt_or_eq with l | rfl
  · rw [ext_lt l]
    exact (h1 i l).mono (fun _ => id) fun y ⟨j, hj, e⟩ => ⟨j, hj, by rw [ext_lt (hj.trans l), e]⟩
  · rw [ext_top]
    exact h2.mono (fun _ => id) fun y ⟨j, hj, e⟩ => ⟨j, hj, by rw [ext_lt hj, e]⟩
theorem Der.base {x : N} (h : B x) : Der B R x := .mk (.inl h)
theorem Der.rule {r : Rl} (hr : r ∈ R) (w : ℕ → N) {x : N} (e : r.head.val w = x)
    (hp : ∀ p ∈ r.prem, Der B R (p.val w)) (hg : ∀ g ∈ r.less, g.1.val w < g.2.val w) : Der B R x :=
  .mk (.inr ⟨r, hr, w, e, hp, hg⟩)

/-! ## The formula says what it should -/
theorem r_rule {r : Rl} (ok : r.ok = true) (u : ℕ → N) : r.f.Realize u ↔
    ∃ w : ℕ → N, Rm (u 1) (md (u 2) (u 4)) (r.head.val w) ∧
      (∀ p ∈ r.prem, ∃ j < u 4, Rm (u 1) (md (u 2) j) (p.val w)) ∧ ∀ g ∈ r.less, g.1.val w < g.2.val w := by
  simp only [Rl.ok, List.all_append, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_flatMap, List.mem_append] at ok
  unfold Rl.f
  rw [r_exs]
  refine exists_congr fun w => ?_
  set u' : ℕ → N := fun j => if 8 ≤ j ∧ j < 8 + 10 then w (j - 8) else u j with hu
  have lo : ∀ j < 8, u' j = u j := fun j hj => if_neg (by omega)
  have ev : ∀ (e : Ex), (∀ i ∈ e.vars, i < 10) → ∀ v : ℕ → N, (∀ j ≥ 8, v j = u' j) → e.t.realize v = e.val w := by
    intro e h v hv
    rw [Ex.r_t]
    refine Ex.val_congr e fun i hi => ?_
    have := h i hi
    rw [hv _ (by omega), hu]; simp only [show 8 ≤ i + 8 ∧ i + 8 < 8 + 10 by omega, and_self, if_true]
    rfl
  have ud : ∀ (v : ℕ → N) (k : ℕ) (d : N), k < 8 → (∀ j ≥ 8, v j = u' j) →
      ∀ j ≥ 8, Function.update v k d j = u' j := fun v k d hk h j hj => by
    rw [Function.update_of_ne (by omega), h j hj]
  have rf : ∀ j ≥ 8, u' j = u' j := fun _ _ => rfl
  rw [Formula.realize_inf, Formula.realize_inf, r_ands, r_ands]
  refine and_congr ?_ (and_congr ?_ ?_)
  · have h1 := ev r.head fun i hi => ok.1.1 i hi
    rw [r_rm]
    · rw [h1 u' rf]; simp only [Term.realize_var, lo 1 (by omega), lo 2 (by omega), lo 4 (by omega)]
    all_goals
      intro t ht d
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · rw [h1 _ (ud _ _ _ (by omega) rf), h1 u' rf]
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun p hp => ?_
    have h1 := ev p fun i hi => ok.1.2 i ⟨p, hp, hi⟩
    rw [r_ex]
    refine exists_congr fun j => ?_
    have rf' := ud u' 5 j (by omega) rf
    rw [Formula.realize_inf, r_lt _ _ _ (by simp) (by simp), r_rm]
    · rw [h1 _ rf']; simp [lo 1 (by omega), lo 2 (by omega), lo 4 (by omega)]
    all_goals
      intro t ht d
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · rw [h1 _ (ud _ _ _ (by omega) rf'), h1 _ rf']
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun g hg => ?_
    have h1 := ev g.1 fun i hi => ok.2 i ⟨g, hg, .inl hi⟩
    have h2 := ev g.2 fun i hi => ok.2 i ⟨g, hg, .inr hi⟩
    rw [r_lt _ _ _ (fun d => by rw [h1 _ (ud _ _ _ (by omega) rf), h1 u' rf])
      (fun d => by rw [h2 _ (ud _ _ _ (by omega) rf), h2 u' rf]), h1 u' rf, h2 u' rf]

theorem r_derF {R : List Rl} (ok : ∀ r ∈ R, r.ok = true) (g : T) (c : N) (hg : ∀ v : ℕ → N, g.realize v = c)
    (v : ℕ → N) : (derF R g).Realize v ↔ Der (fun _ => False) R c := by
  have step : (derF R g).Realize v ↔ ∃ a b n, Rm a (md b n) c ∧ ∀ i < n + 1, ∃ r ∈ R, ∃ w : ℕ → N,
      Rm a (md b i) (r.head.val w) ∧ (∀ p ∈ r.prem, ∃ j < i, Rm a (md b j) (p.val w)) ∧
        ∀ g ∈ r.less, g.1.val w < g.2.val w := by
    unfold derF
    rw [r_ex]; refine exists_congr fun a => ?_
    rw [r_ex]; refine exists_congr fun b => ?_
    rw [r_ex]; refine exists_congr fun n => ?_
    rw [Formula.realize_inf, r_rm _ _ _ _ _ (by simp [hg]) (by simp [hg]), r_all]
    refine and_congr (by simp [hg]) (forall_congr' fun i => ?_)
    rw [Formula.realize_imp, r_lt _ _ _ (by simp) (by simp [r_s]), r_ors]
    refine imp_congr (by simp [r_s, S_eq]) ?_
    simp only [List.mem_map, exists_exists_and_eq_and]
    refine exists_congr fun r => and_congr_right fun hr => ?_
    rw [r_rule (ok r hr)]; simp
  rw [step]
  constructor
  · rintro ⟨a, b, n, h0, h⟩
    refine ⟨pr a b, n, get_eq h0, fun i hi => ?_⟩
    obtain ⟨r, hr, w, h1, h2, h3⟩ := h i (lt_succ.mpr hi)
    exact .inr ⟨r, hr, w, (get_eq h1).symm, fun p hp => by
      obtain ⟨j, a1, a2⟩ := h2 p hp; exact ⟨j, a1, get_eq a2⟩, h3⟩
  · rintro ⟨s, n, h0, h⟩
    obtain ⟨a, b, k⟩ := code_rm (f := fun i => get s i) (by pdf) (n + 1)
    refine ⟨a, b, n, h0 ▸ k n (lt_succ.mpr le_rfl), fun i hi => ?_⟩
    rcases h i (lt_succ.mp hi) with h | ⟨r, hr, w, h1, h2, h3⟩
    · exact h.elim
    · refine ⟨r, hr, w, h1 ▸ k i hi, fun p hp => ?_, h3⟩
      obtain ⟨j, a1, a2⟩ := h2 p hp
      exact ⟨j, a1, a2 ▸ k j (a1.trans hi)⟩

/-- The sentence "the object with standard code e cannot be derived". -/
def never (R : List Rl) (e : Ex) : lang.Sentence := sent (derF R e.t).not
end
theorem r_never [G : Gnd] {R : List Rl} (ok : ∀ r ∈ R, r.ok = true) (e : Ex) (h : e.vars = []) :
    N ⊨ never R e ↔ ¬ Der (fun _ => False) R (e.val fun _ => (0 : N)) :=
  r_sent _ _ fun v => Formula.realize_not.trans (not_congr (r_derF ok _ _ (fun u => by
    rw [Ex.r_t]; exact Ex.val_congr e (by simp [h])) v))
end PAProof
