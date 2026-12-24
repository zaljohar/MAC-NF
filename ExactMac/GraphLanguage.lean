import ZFF.Types
import ExactMac.Solution
import Completeness
import Mathlib.Data.Set.Countable

/-!
# Finite graph comparisons give a solution of the seven clauses

This is the graph comparison criterion (Proposition 5) of the Mac_F
manuscript. A `Sorted` structure has points X, a family of subsets of X,
symmetric relations on X and relations on the family, with the closure
conditions (i)-(iii). Suppose that for every n some such structure has the
same n-round type for its relations on points and its relations on subsets.
Then there is a bijection with the seven clauses. The carriers may vary with n.

Compactness is applied to a language with a sort of positions. The limit is
countable, and playing through an enumeration gives one map of the points
onto the subsets transporting the relations in both directions.
-/

namespace ExactMac.GraphLimit
open FirstOrder Language ZFF.EF

structure Sorted where
  X : Type
  B : (X → Prop) → Prop
  R : (X → X → Prop) → Prop
  Q : ({b // B b} → {b // B b} → Prop) → Prop
  stroke : ∀ a, B a → ∀ b, B b → B fun x => ¬ (a x ∧ b x)
  single : ∀ a, B fun x => x = a
  loops : ∀ r, R r → B fun x => r x x
  diagonal : ∀ b, B b → ∃ r, R r ∧ ∀ x, r x x ↔ b x
  union : ∀ q, Q q → B fun x => ∃ c, q c c ∧ c.1 x
  comp : ∀ q, Q q → ∀ q', Q q' → ∃ s, Q s ∧ ∀ c, s c c ↔
    ∃ x y z d e, IsPair d.1 x y ∧ IsPair e.1 y z ∧ IsPair c.1 x z ∧ q d d ∧ q' e e
  overlap : ∃ q, Q q ∧ ∀ b c, q b c ↔ ∃ x, b.1 x ∧ c.1 x
  hat : ∀ r, R r → ∃ q, Q q ∧ ∀ b, q b b ↔ ∃ x y, IsPair b.1 x y ∧ r x y

namespace Sorted
variable (A : Sorted)
def points : Frame.{0,0} := ⟨A.X, {r // A.R r}, fun r => r.1⟩
def sets : Frame.{0,0} := ⟨{b // A.B b}, {q // A.Q q}, fun q => q.1⟩
end Sorted

/-! ## The one-sorted language -/

inductive GR : ℕ → Type
  | srt : Fin 4 → GR 1
  | lvl : ℕ → GR 1
  | tr : GR 3
  | mt : GR 3

def LG : Language := ⟨fun _ => Empty, GR⟩

/-- Points 0, subsets 1, relations on points 2, relations on subsets 3. -/
structure Rels (U : Type) where
  S : Fin 4 → U → Prop
  G : ℕ → U → Prop
  T : U → U → U → Prop
  M : U → U → U → Prop

def Rels.str {U : Type} (H : Rels U) : LG.Structure U where
  funMap := fun f => f.elim
  RelMap := fun r => match r with
    | .srt i => fun w => H.S i (w 0)
    | .lvl k => fun w => H.G k (w 0)
    | .tr => fun w => H.T (w 0) (w 1) (w 2)
    | .mt => fun w => H.M (w 0) (w 1) (w 2)

def rels (U : Type) [LG.Structure U] : Rels U where
  S i x := Structure.RelMap (L := LG) (GR.srt i) ![x]
  G k x := Structure.RelMap (L := LG) (GR.lvl k) ![x]
  T x y z := Structure.RelMap (L := LG) GR.tr ![x,y,z]
  M x y z := Structure.RelMap (L := LG) GR.mt ![x,y,z]

theorem rels_str {U : Type} (H : Rels U) : @rels U H.str = H := rfl

abbrev Q (n : ℕ) := LG.BoundedFormula Empty n
def v {n} (i : Fin n) : LG.Term (Empty ⊕ Fin n) := .var (.inr i)
def srt {n} (i : Fin 4) (x : Fin n) : Q n := .rel (GR.srt i) ![v x]
def lvl {n} (k : ℕ) (x : Fin n) : Q n := .rel (GR.lvl k) ![v x]
def tr {n} (x y z : Fin n) : Q n := .rel GR.tr ![v x, v y, v z]
def mt {n} (x y z : Fin n) : Q n := .rel GR.mt ![v x, v y, v z]
def eq {n} (x y : Fin n) : Q n := .equal (v x) (v y)

variable {U : Type} {n : ℕ}
def sat [LG.Structure U] (φ : Q n) (w : Fin n → U) : Prop := φ.Realize Empty.elim w

section
variable [LG.Structure U] (w : Fin n → U)
theorem sat_srt (i x) : sat (srt i x) w ↔ (rels U).S i (w x) := by
  change Structure.RelMap (L := LG) (GR.srt i) _ ↔ Structure.RelMap (L := LG) (GR.srt i) _
  apply iff_of_eq; congr 1; funext i; fin_cases i; rfl
theorem sat_lvl (i x) : sat (lvl i x) w ↔ (rels U).G i (w x) := by
  change Structure.RelMap (L := LG) (GR.lvl i) _ ↔ Structure.RelMap (L := LG) (GR.lvl i) _
  apply iff_of_eq; congr 1; funext i; fin_cases i; rfl
theorem sat_tr (x y z) : sat (tr x y z) w ↔ (rels U).T (w x) (w y) (w z) := by
  change Structure.RelMap (L := LG) GR.tr _ ↔ Structure.RelMap (L := LG) GR.tr _
  apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl
theorem sat_mt (x y z) : sat (mt x y z) w ↔ (rels U).M (w x) (w y) (w z) := by
  change Structure.RelMap (L := LG) GR.mt _ ↔ Structure.RelMap (L := LG) GR.mt _
  apply iff_of_eq; congr 1; funext i; fin_cases i <;> rfl
theorem sat_eq (x y : Fin n) : sat (eq x y) w ↔ w x = w y := Iff.rfl
theorem sat_all (a : Q (n+1)) : sat a.all w ↔ ∀ x, sat a (Fin.snoc w x) := Iff.rfl
theorem sat_ex (a : Q (n+1)) : sat a.ex w ↔ ∃ x, sat a (Fin.snoc w x) :=
  BoundedFormula.realize_ex
theorem sat_inf (a b : Q n) : sat (a ⊓ b) w ↔ sat a w ∧ sat b w := BoundedFormula.realize_inf
theorem sat_sup (a b : Q n) : sat (a ⊔ b) w ↔ sat a w ∨ sat b w := BoundedFormula.realize_sup
theorem sat_imp (a b : Q n) : sat (a.imp b) w ↔ (sat a w → sat b w) := Iff.rfl
theorem sat_iff (a b : Q n) : sat (a.iff b) w ↔ (sat a w ↔ sat b w) := BoundedFormula.realize_iff
theorem sat_not (a : Q n) : sat a.not w ↔ ¬ sat a w := Iff.rfl
theorem sent_eval (a : Q 0) : U ⊨ a ↔ sat a (Fin.elim0 : Fin 0 → U) := by
  rw [Sentence.Realize, Formula.Realize]
  have h : (default : Empty → U) = Empty.elim := Subsingleton.elim _ _
  have k : (default : Fin 0 → U) = Fin.elim0 := Subsingleton.elim _ _
  rw [h, k]; rfl
end

/-- Quantifiers restricted to a sort. -/
def alls (i : Fin 4) (a : Q (n+1)) : Q n := .all (.imp (srt i (Fin.last n)) a)
def exs (i : Fin 4) (a : Q (n+1)) : Q n := .ex (srt i (Fin.last n) ⊓ a)
theorem sat_alls [LG.Structure U] (w : Fin n → U) (i) (a : Q (n+1)) :
    sat (alls i a) w ↔ ∀ x, (rels U).S i x → sat a (Fin.snoc w x) := by
  simp only [alls, sat_all, sat_imp, sat_srt, Fin.snoc_last]
theorem sat_exs [LG.Structure U] (w : Fin n → U) (i) (a : Q (n+1)) :
    sat (exs i a) w ↔ ∃ x, (rels U).S i x ∧ sat a (Fin.snoc w x) := by
  simp only [exs, sat_ex, sat_inf, sat_srt, Fin.snoc_last]

/-- b = {x,y} among the points. -/
def pr (b x y : Fin n) : Q n := alls 0 ((tr b.castSucc (Fin.last n) (Fin.last n)).iff
  (eq (Fin.last n) x.castSucc ⊔ eq (Fin.last n) y.castSucc))

def Rels.Pr (H : Rels U) (b x y : U) : Prop := ∀ t, H.S 0 t → (H.T b t t ↔ t = x ∨ t = y)

theorem sat_pr [LG.Structure U] (w : Fin n → U) (b x y) :
    sat (pr b x y) w ↔ (rels U).Pr (w b) (w x) (w y) := by
  simp only [pr, sat_alls, sat_iff, sat_tr, sat_sup, sat_eq, Fin.snoc_last, Fin.snoc_castSucc,
    Rels.Pr]

/-- The closure conditions and the atomic laws. -/
structure Rels.Core (H : Rels U) : Prop where
  ext : ∀ a, H.S 1 a → ∀ b, H.S 1 b → (∀ x, H.S 0 x → (H.T a x x ↔ H.T b x x)) → a = b
  stroke : ∀ a, H.S 1 a → ∀ b, H.S 1 b → ∃ c, H.S 1 c ∧
    ∀ x, H.S 0 x → (H.T c x x ↔ ¬ (H.T a x x ∧ H.T b x x))
  single : ∀ a, H.S 0 a → ∃ c, H.S 1 c ∧ ∀ x, H.S 0 x → (H.T c x x ↔ x = a)
  loops : ∀ r, H.S 2 r → ∃ c, H.S 1 c ∧ ∀ x, H.S 0 x → (H.T c x x ↔ H.T r x x)
  diagonal : ∀ c, H.S 1 c → ∃ r, H.S 2 r ∧ ∀ x, H.S 0 x → (H.T r x x ↔ H.T c x x)
  union : ∀ q, H.S 3 q → ∃ b, H.S 1 b ∧ ∀ x, H.S 0 x →
    (H.T b x x ↔ ∃ c, H.S 1 c ∧ H.T q c c ∧ H.T c x x)
  comp : ∀ q, H.S 3 q → ∀ q', H.S 3 q' → ∃ s, H.S 3 s ∧ ∀ c, H.S 1 c → (H.T s c c ↔
    ∃ x, H.S 0 x ∧ ∃ y, H.S 0 y ∧ ∃ z, H.S 0 z ∧ ∃ d, H.S 1 d ∧ ∃ e, H.S 1 e ∧
      H.Pr d x y ∧ H.Pr e y z ∧ H.Pr c x z ∧ H.T q d d ∧ H.T q' e e)
  overlap : ∃ q, H.S 3 q ∧ ∀ b, H.S 1 b → ∀ c, H.S 1 c →
    (H.T q b c ↔ ∃ x, H.S 0 x ∧ H.T b x x ∧ H.T c x x)
  hat : ∀ r, H.S 2 r → ∃ q, H.S 3 q ∧ ∀ b, H.S 1 b → (H.T q b b ↔
    ∃ x, H.S 0 x ∧ ∃ y, H.S 0 y ∧ H.Pr b x y ∧ H.T r x y)
  start : ∃ p, H.G 0 p
  apart : ∀ x, ¬ (H.S 0 x ∧ H.S 2 x) ∧ ¬ (H.S 1 x ∧ H.S 3 x)

/-- The laws at positions reached after at most k moves. -/
structure Rels.Step (H : Rels U) (k : ℕ) : Prop where
  sorts : ∀ p, H.G k p → ∀ x y, H.M p x y → (H.S 0 x ∧ H.S 1 y) ∨ (H.S 2 x ∧ H.S 3 y)
  same : ∀ p, H.G k p → ∀ x y, H.M p x y → ∀ x' y', H.M p x' y' →
    H.S 0 x → H.S 0 x' → (x = x' ↔ y = y')
  test : ∀ p, H.G k p → ∀ r q, H.M p r q → ∀ x y, H.M p x y → ∀ x' y', H.M p x' y' →
    H.S 2 r → H.S 0 x → H.S 0 x' → (H.T r x x' ↔ H.T q y y')
  forth : ∀ p, H.G k p → ∀ x, (H.S 0 x ∨ H.S 2 x) → ∃ p' y, H.G (k+1) p' ∧
    H.M p' x y ∧ ∀ a b, H.M p a b → H.M p' a b
  back : ∀ p, H.G k p → ∀ y, (H.S 1 y ∨ H.S 3 y) → ∃ p' x, H.G (k+1) p' ∧
    H.M p' x y ∧ ∀ a b, H.M p a b → H.M p' a b

def coreAx : Q 0 :=
  (alls 1 (alls 1 (.imp (alls 0 ((tr 0 2 2).iff (tr 1 2 2))) (eq 0 1)))) ⊓
  ((alls 1 (alls 1 (exs 1 (alls 0 ((tr 2 3 3).iff (tr 0 3 3 ⊓ tr 1 3 3).not))))) ⊓
  ((alls 0 (exs 1 (alls 0 ((tr 1 2 2).iff (eq 2 0))))) ⊓
  ((alls 2 (exs 1 (alls 0 ((tr 1 2 2).iff (tr 0 2 2))))) ⊓
  ((alls 1 (exs 2 (alls 0 ((tr 1 2 2).iff (tr 0 2 2))))) ⊓
  ((alls 3 (exs 1 (alls 0 ((tr 1 2 2).iff (exs 1 (tr 0 3 3 ⊓ tr 3 2 2)))))) ⊓
  ((alls 3 (alls 3 (exs 3 (alls 1 ((tr 2 3 3).iff
    (exs 0 (exs 0 (exs 0 (exs 1 (exs 1 (pr 7 4 5 ⊓ (pr 8 5 6 ⊓ (pr 3 4 6 ⊓
      (tr 0 7 7 ⊓ tr 1 8 8)))))))))))))) ⊓
  ((exs 3 (alls 1 (alls 1 ((tr 0 1 2).iff (exs 0 (tr 1 3 3 ⊓ tr 2 3 3)))))) ⊓
  ((alls 2 (exs 3 (alls 1 ((tr 1 2 2).iff (exs 0 (exs 0 (pr 2 3 4 ⊓ tr 0 3 4))))))) ⊓
  ((.ex (lvl 0 0)) ⊓
  (.all ((srt 0 0 ⊓ srt 2 0).not ⊓ (srt 1 0 ⊓ srt 3 0).not)))))))))))



set_option maxHeartbeats 1000000 in
theorem core_eval [LG.Structure U] : U ⊨ coreAx ↔ (rels U).Core := by
  rw [sent_eval]
  simp only [coreAx, sat_inf, sat_alls, sat_exs, sat_imp, sat_iff, sat_not, sat_tr, sat_eq,
    sat_pr, sat_ex, sat_all, sat_srt, sat_lvl]
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  · intro h
    exact ⟨h.ext,h.stroke,h.single,h.loops,h.diagonal,h.union,h.comp,h.overlap,h.hat,h.start,h.apart⟩

def stepAx (k : ℕ) : Q 0 := .all (.imp (lvl k 0) (
  (.all (.all (.imp (mt 0 1 2) ((srt 0 1 ⊓ srt 1 2) ⊔ (srt 2 1 ⊓ srt 3 2))))) ⊓
  ((.all (.all (.imp (mt 0 1 2) (.all (.all (.imp (mt 0 3 4)
    (.imp (srt 0 1) (.imp (srt 0 3) ((eq 1 3).iff (eq 2 4)))))))))) ⊓
  ((.all (.all (.imp (mt 0 1 2) (.all (.all (.imp (mt 0 3 4) (.all (.all (.imp (mt 0 5 6)
    (.imp (srt 2 1) (.imp (srt 0 3) (.imp (srt 0 5)
      ((tr 1 3 5).iff (tr 2 4 6)))))))))))))) ⊓
  ((.all (.imp (srt 0 1 ⊔ srt 2 1) (.ex (.ex (lvl (k+1) 2 ⊓ (mt 2 1 3 ⊓
    .all (.all (.imp (mt 0 4 5) (mt 2 4 5))))))))) ⊓
  (.all (.imp (srt 1 1 ⊔ srt 3 1) (.ex (.ex (lvl (k+1) 2 ⊓ (mt 2 3 1 ⊓
    .all (.all (.imp (mt 0 4 5) (mt 2 4 5))))))))))))))

set_option maxHeartbeats 1000000 in
theorem step_eval [LG.Structure U] (k : ℕ) : U ⊨ stepAx k ↔ (rels U).Step k := by
  rw [sent_eval]
  simp only [stepAx, sat_inf, sat_sup, sat_all, sat_ex, sat_imp, sat_iff, sat_tr, sat_mt,
    sat_eq, sat_srt, sat_lvl]
  constructor
  · intro h
    exact ⟨fun p g => (h p g).1, fun p g => (h p g).2.1, fun p g => (h p g).2.2.1,
      fun p g => (h p g).2.2.2.1, fun p g => (h p g).2.2.2.2⟩
  · intro h p g
    exact ⟨h.sorts p g, h.same p g, h.test p g, h.forth p g, h.back p g⟩

/-! ## The countable limit -/

theorem symbols_countable : Countable LG.Symbols := by
  let g : (Fin 4 ⊕ ℕ) ⊕ Bool → LG.Symbols
    | .inl (.inl i) => .inr ⟨1, GR.srt i⟩
    | .inl (.inr k) => .inr ⟨1, GR.lvl k⟩
    | .inr true => .inr ⟨3, GR.tr⟩
    | .inr false => .inr ⟨3, GR.mt⟩
  have h : Function.Surjective g := by
    rintro (⟨_, f⟩ | ⟨k, r⟩)
    · exact Empty.elim f
    · cases r with
      | srt i => exact ⟨.inl (.inl i), rfl⟩
      | lvl i => exact ⟨.inl (.inr i), rfl⟩
      | tr => exact ⟨.inr true, rfl⟩
      | mt => exact ⟨.inr false, rfl⟩
  exact h.countable

end ExactMac.GraphLimit
