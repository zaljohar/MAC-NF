import BoffaF.Diagonal
import Mathlib.Data.Fintype.Pi

/-!
# Executable tableau certificates for the two actual source signatures

The certificate type stores syntax and rule choices. There are no fields of
type "is an axiom", "is fresh", or "is a derivation". The checker tests
the entries against the current branch and computes the branches for both
subproofs of a cut. The source leaves name instances of the axiom schemes.

All these operations are on Lean data. To represent the same predicate in
a nonstandard model one needs a coding of the finite data and of the
computations. The standard equivalences below make no transfer assumption.
-/

namespace ProofCoding.Tableau
open FirstOrder Language Ground
open StrictHomogeneity
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa
open BoffaF.Obstruction

section Decision

variable {L : Language.{0,0}} [∀ k, DecidableEq (L.Functions k)]
    [∀ k, DecidableEq (L.Relations k)]

/-- Keep the arity with the symbol and its tuple, so comparison is
decidable even for an arbitrary finitary signature. -/
private abbrev Args (L : Language.{0,0}) (X : Type) :=
  Σ k : ℕ, L.Relations k × (Fin k → X)

private def app {n : ℕ} (a : Args L (L.Term (Empty ⊕ Fin n))) : Form L n :=
  .rel a.2.1 a.2.2

private def sameFormula : {n : ℕ} → Form L n → Form L n → Bool
  | _, .falsum, .falsum => true
  | _, .equal a b, .equal c d => decide (a = c ∧ b = d)
  | n, .rel r xs, .rel s ys =>
    decide ((⟨_,r,xs⟩ : Args L (L.Term (Empty ⊕ Fin n))) = ⟨_,s,ys⟩)
  | _, .imp a b, .imp c d => sameFormula a c && sameFormula b d
  | _, .all a, .all b => sameFormula a b
  | _, _, _ => false

private theorem sameFormula_refl {n : ℕ} (x : Form L n) : sameFormula x x = true := by
  induction x with
  | falsum => rfl
  | equal => simp [sameFormula]
  | rel => simp [sameFormula]
  | imp _ _ ha hb => simp [sameFormula,ha,hb]
  | all _ ha => simp [sameFormula,ha]

private theorem sameFormula_sound {n : ℕ} (x y : Form L n) :
    sameFormula x y = true → x = y := by
  induction x with
  | falsum => cases y <;> simp [sameFormula]
  | equal a b => cases y <;> simp [sameFormula]
  | rel r xs =>
    cases y with
    | rel s ys =>
      intro h
      rw [sameFormula,decide_eq_true_eq] at h
      exact congrArg app h
    | _ => simp [sameFormula]
  | imp a b ha hb =>
    cases y with
    | imp c d =>
      intro h
      have ab : sameFormula a c = true ∧ sameFormula b d = true :=
        Bool.and_eq_true_iff.mp h
      rw [ha c ab.1,hb d ab.2]
    | _ => simp [sameFormula]
  | all a ha =>
    cases y with
    | all b =>
      intro h
      rw [ha b h]
    | _ => simp [sameFormula]

private def formulaDec (n : ℕ) : DecidableEq (Form L n) :=
  fun a b => decidable_of_iff (sameFormula a b = true)
    ⟨sameFormula_sound a b,fun e => e ▸ sameFormula_refl a⟩

private abbrev Packet (L : Language.{0,0}) :=
  (Terms L × Terms L) ⊕ Args L (Terms L) ⊕ (Σ n : ℕ, Form L n × Env L n)

private def pack : Node L → Packet L
  | .eq a b => .inl (a,b)
  | .rel r v => .inr (.inl ⟨_,r,v⟩)
  | .holds p w => .inr (.inr ⟨_,p,w⟩)

private def unpack : Packet L → Node L
  | .inl (a,b) => .eq a b
  | .inr (.inl ⟨_,r,v⟩) => .rel r v
  | .inr (.inr ⟨_,p,w⟩) => .holds p w

private theorem roundtrip (a : Node L) : unpack (pack a) = a := by cases a <;> rfl

private def nodeDec : DecidableEq (Node L) := by
  letI : ∀ n, DecidableEq (Form L n) := formulaDec
  letI : DecidableEq (Terms L) := inferInstanceAs (DecidableEq (L.Term ℕ))
  letI d1 : DecidableEq (Args L (Terms L)) := inferInstance
  letI d2 : DecidableEq (Σ n : ℕ, Form L n × Env L n) := inferInstance
  letI d3 : DecidableEq (Packet L) := inferInstance
  intro a b
  exact decidable_of_iff (pack a = pack b)
    ⟨fun h => (roundtrip a).symm.trans ((congrArg unpack h).trans (roundtrip b)),congrArg pack⟩

end Decision

/-- Data naming instances, with a computable side condition. -/
structure Family (L : Language.{0,0}) (I : Type) where
  emit : I → L.Sentence
  valid : I → Bool

variable {L : Language.{0,0}} {I : Type}

def Presents (A : Family L I) (T : L.Theory) : Prop :=
  ∀ s, s ∈ T ↔ ∃ i, A.valid i = true ∧ A.emit i = s

/-- The thirteen possible initial patterns of Ground.Bad, as data. -/
inductive Leaf (L : Language.{0,0}) (I : Type) where
  | source (i : I)
  | refl (s : Terms L)
  | symm (s t : Terms L)
  | trans (s t u : Terms L)
  | func {k : ℕ} (f : L.Functions k) (u v : Env L k)
  | rel {k : ℕ} (r : L.Relations k) (u v : Env L k)
  | bot {n : ℕ} (w : Env L n)
  | eq {n : ℕ} (w : Env L n) (s t : L.Term (Empty ⊕ Fin n)) (b : Bool)
  | atom {n k : ℕ} (w : Env L n) (r : L.Relations k)
      (ts : Fin k → L.Term (Empty ⊕ Fin n)) (b : Bool)
  | mp {n : ℕ} (w : Env L n) (p q : Form L n)
  | impLeft {n : ℕ} (w : Env L n) (p q : Form L n)
  | impRight {n : ℕ} (w : Env L n) (p q : Form L n)
  | all {n : ℕ} (w : Env L n) (p : Form L (n+1)) (t : Terms L)

abbrev Branch (L : Language.{0,0}) := List (Bool × Node L)

def Leaf.allowed (A : Family L I) : Leaf L I → Bool
  | .source i => A.valid i
  | _ => true

def Leaf.needs (A : Family L I) : Leaf L I → Branch L
  | .source i => [(false,entry (A.emit i))]
  | .refl s => [(false,.eq s s)]
  | .symm s t => [(true,.eq s t),(false,.eq t s)]
  | .trans s t u => [(true,.eq s t),(true,.eq t u),(false,.eq s u)]
  | .func f u v => (false,.eq (.func f u) (.func f v)) :: pointwise u v
  | .rel r u v => (true,.rel r u) :: (false,.rel r v) :: pointwise u v
  | .bot w => [(true,.holds .falsum w)]
  | .eq w s t b => [(b,.holds (.equal s t) w),(!b,.eq (plug w s) (plug w t))]
  | .atom w r ts b => [(b,.holds (.rel r ts) w),(!b,.rel r (fun i => plug w (ts i)))]
  | .mp w p q => [(true,.holds (.imp p q) w),(true,.holds p w),(false,.holds q w)]
  | .impLeft w p q => [(false,.holds (.imp p q) w),(false,.holds p w)]
  | .impRight w p q => [(false,.holds (.imp p q) w),(true,.holds q w)]
  | .all w p t => [(true,.holds (.all p) w),(false,.holds p (Fin.snoc w t))]

variable {A : Family L I} {T : L.Theory}

theorem Leaf.sound (H : Presents A T) (d : Leaf L I) (h : d.allowed A = true) :
    Bad T (d.needs A) := by
  cases d with
  | source i => exact .source _ ((H _).mpr ⟨i,h,rfl⟩)
  | refl s => exact .refl s
  | symm s t => exact .symm s t
  | trans s t u => exact .trans s t u
  | func f u v => exact .func f u v
  | rel r u v => exact .rel r u v
  | bot w => exact .bot w
  | eq w s t b => exact .eq w s t b
  | atom w r ts b => exact .atom w r ts b
  | mp w p q => exact .mp w p q
  | impLeft w p q => exact .impLeft w p q
  | impRight w p q => exact .impRight w p q
  | all w p t => exact .all w p t

theorem Leaf.complete (H : Presents A T) {Γ : Branch L} (h : Bad T Γ) :
    ∃ d : Leaf L I, d.allowed A = true ∧ d.needs A = Γ := by
  cases h with
  | source s hs =>
    obtain ⟨i,hi,rfl⟩ := (H s).mp hs
    exact ⟨.source i,hi,rfl⟩
  | refl s => exact ⟨.refl s,rfl,rfl⟩
  | symm s t => exact ⟨.symm s t,rfl,rfl⟩
  | trans s t u => exact ⟨.trans s t u,rfl,rfl⟩
  | func f u v => exact ⟨.func f u v,rfl,rfl⟩
  | rel r u v => exact ⟨.rel r u v,rfl,rfl⟩
  | bot w => exact ⟨.bot w,rfl,rfl⟩
  | eq w s t b => exact ⟨.eq w s t b,rfl,rfl⟩
  | atom w r ts b => exact ⟨.atom w r ts b,rfl,rfl⟩
  | mp w p q => exact ⟨.mp w p q,rfl,rfl⟩
  | impLeft w p q => exact ⟨.impLeft w p q,rfl,rfl⟩
  | impRight w p q => exact ⟨.impRight w p q,rfl,rfl⟩
  | all w p t => exact ⟨.all w p t,rfl,rfl⟩

inductive Tree (L : Language.{0,0}) (I : Type) where
  | clash (d : Leaf L I)
  | opposite (a : Node L)
  | cut (a : Node L) (yes no : Tree L I)
  | witness (a : Node L) (i : ℕ) (child : Tree L I)

section Checker
variable [∀ k, DecidableEq (L.Functions k)] [∀ k, DecidableEq (L.Relations k)]

local instance : DecidableEq (Node L) := nodeDec

def check (A : Family L I) : Tree L I → Branch L → Bool
  | .clash d, Γ => d.allowed A && (d.needs A).all (fun q => decide (q ∈ Γ))
  | .opposite a, Γ => decide ((true,a) ∈ Γ) && decide ((false,a) ∈ Γ)
  | .cut a l r, Γ => check A l ((true,a)::Γ) && check A r ((false,a)::Γ)
  | .witness a i t, Γ =>
    match inst a with
    | none => false
    | some f => decide ((false,a) ∈ Γ) &&
      (Γ.all (fun q => decide (i ∉ supp q.2)) && check A t ((false,f i)::Γ))

theorem check_sound (H : Presents A T) (t : Tree L I) (Γ : Branch L)
    (h : check A t Γ = true) : Derivation T Γ := by
  induction t generalizing Γ with
  | clash d =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
    exact .clash (Leaf.sound H d h.1) (fun {_} hx => h.2 _ hx)
  | opposite a =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    exact .opposite h.1 h.2
  | cut a l r il ir =>
    rw [check,Bool.and_eq_true] at h
    exact .cut a (il _ h.1) (ir _ h.2)
  | witness a i t ih =>
    cases e : inst a with
    | none => simp [check,e] at h
    | some f =>
      simp only [check,e,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
      exact .witness h.1 e i h.2.1 (ih _ h.2.2)

theorem check_complete (H : Presents A T) {Γ : Branch L} (h : Derivation T Γ) :
    ∃ t : Tree L I, check A t Γ = true := by
  induction h with
  | clash bad sub =>
    obtain ⟨d,hd,rfl⟩ := Leaf.complete H bad
    refine ⟨.clash d,?_⟩
    simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨hd,fun _ hx => sub hx⟩
  | @opposite Γ a pos neg =>
    refine ⟨.opposite a,?_⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨pos,neg⟩
  | cut a _ _ il ir =>
    obtain ⟨l,hl⟩ := il
    obtain ⟨r,hr⟩ := ir
    exact ⟨.cut a l r,by rw [check,Bool.and_eq_true]; exact ⟨hl,hr⟩⟩
  | @witness Γ a f neg hi i fresh _ ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨.witness a i t,?_⟩
    simp only [check,hi,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
    exact ⟨neg,fresh,ht⟩

theorem accepts_iff (H : Presents A T) (Γ : Branch L) :
    (∃ t : Tree L I, check A t Γ = true) ↔ Derivation T Γ :=
  ⟨fun ⟨t,h⟩ => check_sound H t Γ h,check_complete H⟩

end Checker

/-! ## Boffa–Mac Lane and named arithmetic instances -/

/-- A syntax for pure bounded formulas. The only binder forms a guard
against an atom in the *old* context. -/
inductive Delta : ℕ → Type where
  | bot {n} : Delta n
  | equal {n} (a b : Atom Empty n) : Delta n
  | mem {n} (a b : Atom Empty n) : Delta n
  | imp {n} (p q : Delta n) : Delta n
  | ball {n} (a : Atom Empty n) (p : Delta (n+1)) : Delta n

def Delta.erase : {n : ℕ} → Delta n → Fml Empty n
  | _, .bot => .bot
  | _, .equal a b => .equal a b
  | _, .mem a b => .mem a b
  | _, .imp p q => .imp p.erase q.erase
  | n, .ball a p =>
    .all (.imp (.mem (.var (Fin.last n)) (a.rename Fin.castSucc)) p.erase)

theorem Delta.sound {n : ℕ} (x : Delta n) : Delta0 x.erase := by
  induction x with
  | bot => exact .bot
  | equal a b => exact .equal a b
  | mem a b => exact .mem a b
  | imp _ _ ih ig => exact .imp ih ig
  | ball a _ ih => exact .ball a ih

theorem Delta.complete {n : ℕ} {p : Fml Empty n} (h : Delta0 p) :
    ∃ x : Delta n, x.erase = p := by
  induction h with
  | bot => exact ⟨.bot,rfl⟩
  | equal a b => exact ⟨.equal a b,rfl⟩
  | mem a b => exact ⟨.mem a b,rfl⟩
  | imp _ _ ih ig =>
    obtain ⟨x,rfl⟩ := ih
    obtain ⟨y,rfl⟩ := ig
    exact ⟨.imp x y,rfl⟩
  | ball a _ ih =>
    obtain ⟨x,rfl⟩ := ih
    exact ⟨.ball a x,rfl⟩

inductive BName where
  | ext
  | empty
  | pair
  | union
  | power
  | infinity
  | foundation
  | transitive
  | separation (n : ℕ) (p : Delta (n+1))
  | rank
  | bijective
  | automorphism
  | cardinal

def BName.emit : BName → BLang.Sentence
  | .ext => ExactFO.pure extensionalitySentence
  | .empty => ExactFO.pure emptySentence
  | .pair => ExactFO.pure pairingSentence
  | .union => ExactFO.pure unionSentence
  | .power => ExactFO.pure powerSetSentence
  | .infinity => ExactFO.pure ExactZF.infinitySentence
  | .foundation => ExactFO.pure foundationSentence
  | .transitive => ExactFO.pure MacLane.transitiveContainmentSentence
  | .separation _ p => ExactFO.pure (separationSentence p.erase)
  | .rank => ExactFO.pure MacLane.rankSentence
  | .bijective => ExactFO.Source.bijectiveAx
  | .automorphism => ExactFO.Source.automorphismAx
  | .cardinal => ExactFO.Source.cardinalAx MacLane.cmp

def bFamily : Family BLang BName := ⟨BName.emit,fun _ => true⟩

theorem bPresents : Presents bFamily B := by
  intro s
  constructor
  · rintro (⟨φ,hφ,rfl⟩ | h)
    · change MacLane.BaseAxiom φ at hφ
      cases hφ with
      | ext => exact ⟨.ext,rfl,rfl⟩
      | empty => exact ⟨.empty,rfl,rfl⟩
      | pair => exact ⟨.pair,rfl,rfl⟩
      | union => exact ⟨.union,rfl,rfl⟩
      | power => exact ⟨.power,rfl,rfl⟩
      | infinity => exact ⟨.infinity,rfl,rfl⟩
      | foundation => exact ⟨.foundation,rfl,rfl⟩
      | transitive => exact ⟨.transitive,rfl,rfl⟩
      | separation n φ hp =>
        obtain ⟨p,rfl⟩ := Delta.complete hp
        exact ⟨.separation n p,rfl,rfl⟩
      | rank => exact ⟨.rank,rfl,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨.bijective,rfl,rfl⟩
      · exact ⟨.automorphism,rfl,rfl⟩
      · exact ⟨.cardinal,rfl,rfl⟩
  · rintro ⟨a,_,rfl⟩
    cases a with
    | ext => exact Or.inl ⟨_,MacLane.BaseAxiom.ext,rfl⟩
    | empty => exact Or.inl ⟨_,MacLane.BaseAxiom.empty,rfl⟩
    | pair => exact Or.inl ⟨_,MacLane.BaseAxiom.pair,rfl⟩
    | union => exact Or.inl ⟨_,MacLane.BaseAxiom.union,rfl⟩
    | power => exact Or.inl ⟨_,MacLane.BaseAxiom.power,rfl⟩
    | infinity => exact Or.inl ⟨_,MacLane.BaseAxiom.infinity,rfl⟩
    | foundation => exact Or.inl ⟨_,MacLane.BaseAxiom.foundation,rfl⟩
    | transitive => exact Or.inl ⟨_,MacLane.BaseAxiom.transitive,rfl⟩
    | separation n p => exact Or.inl ⟨_,MacLane.BaseAxiom.separation n _ p.sound,rfl⟩
    | rank => exact Or.inl ⟨_,MacLane.BaseAxiom.rank,rfl⟩
    | bijective => exact Or.inr (Or.inl rfl)
    | automorphism => exact Or.inr (Or.inr (Or.inl rfl))
    | cardinal => exact Or.inr (Or.inr (Or.inr rfl))

def augment (A : Family L I) (s : L.Sentence) : Family L (Option I) where
  emit
    | some i => A.emit i
    | none => s
  valid
    | some i => A.valid i
    | none => true

theorem presents_augment (H : Presents A T) (s : L.Sentence) :
    Presents (augment A s) (T ∪ {s}) := by
  intro t
  constructor
  · rintro (h | h)
    · obtain ⟨a,ha,ht⟩ := (H t).mp h
      exact ⟨some a,ha,ht⟩
    · exact ⟨none,rfl,Eq.symm h⟩
  · rintro ⟨_ | a,h,rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ((H _).mpr ⟨a,h,rfl⟩)

/-! ## Stratified comprehension with all parameter lengths -/

/-- A proposed type for each binder, with branches free to use different
types for their local variables. The checker retains the original integers. -/
inductive Hint : ℕ → Type where
  | bot {n} : Hint n
  | equal {n} (a b : Atom Empty n) : Hint n
  | mem {n} (a b : Atom Empty n) : Hint n
  | imp {n} (p q : Hint n) : Hint n
  | all {n} (t : ℤ) (p : Hint (n+1)) : Hint n

def Hint.erase : {n : ℕ} → Hint n → Fml Empty n
  | _, .bot => .bot
  | _, .equal a b => .equal a b
  | _, .mem a b => .mem a b
  | _, .imp p q => .imp p.erase q.erase
  | _, .all _ p => .all p.erase

def Hint.test : {n : ℕ} → Hint n → (Fin n → ℤ) → Bool
  | _, .bot, _ => true
  | _, .equal a b, ρ => decide (a.level ρ = b.level ρ)
  | _, .mem a b, ρ => decide (b.level ρ = a.level ρ + 1)
  | _, .imp p q, ρ => p.test ρ && q.test ρ
  | _, .all t p, ρ => p.test (Fin.snoc ρ t)

theorem Hint.sound {n} (x : Hint n) (ρ : Fin n → ℤ) (h : x.test ρ = true) :
    Typed none x.erase ρ := by
  induction x with
  | bot => trivial
  | equal a b =>
    change decide (a.level ρ = b.level ρ) = true at h
    have h' := of_decide_eq_true h
    exact h'
  | mem a b =>
    change decide (b.level ρ = a.level ρ + 1) = true at h
    have h' := of_decide_eq_true h
    exact h'
  | imp p q hp hq =>
    have ok : p.test ρ = true ∧ q.test ρ = true := Bool.and_eq_true_iff.mp h
    exact ⟨hp ρ ok.1,hq ρ ok.2⟩
  | all t p hp => exact ⟨t,trivial,hp (Fin.snoc ρ t) h⟩

theorem Hint.complete {n} (φ : Fml Empty n) {ρ} (h : Typed none φ ρ) :
    ∃ x : Hint n, x.erase = φ ∧ x.test ρ = true := by
  induction φ with
  | bot => exact ⟨.bot,rfl,rfl⟩
  | equal a b =>
    change a.level ρ = b.level ρ at h
    exact ⟨.equal a b,rfl,decide_eq_true h⟩
  | mem a b =>
    change b.level ρ = a.level ρ + 1 at h
    exact ⟨.mem a b,rfl,decide_eq_true h⟩
  | imp p q hp hq =>
    obtain ⟨a,ha,ta⟩ := hp h.1
    obtain ⟨b,hb,tb⟩ := hq h.2
    refine ⟨.imp a b,?_,?_⟩
    · simp only [erase,ha,hb]
    · simp [test,ta,tb]
  | all p hp =>
    obtain ⟨t,_,ht⟩ := h
    obtain ⟨a,ha,ta⟩ := hp ht
    exact ⟨.all t a,congrArg Fml.all ha,ta⟩

inductive NFName where
  | ext
  | comp (n : ℕ) (p : Hint (n+1)) (ρ : Fin (n+1) → ℤ)

def nfFamily : Family WeakBoffa.NFLanguage NFName where
  emit
    | .ext => WeakBoffa.nfFormula extensionalitySentence
    | .comp _ p _ => WeakBoffa.nfFormula (WeakBoffa.compSentence p.erase)
  valid
    | .ext => true
    | .comp _ p ρ => p.test ρ

theorem nfPresents : Presents nfFamily WeakBoffa.NFTheory := by
  intro s
  constructor
  · rintro ⟨φ,hφ,rfl⟩
    change WeakBoffa.NFAxiom φ at hφ
    cases hφ with
    | ext => exact ⟨.ext,rfl,rfl⟩
    | @comp n φ h =>
      obtain ⟨ρ,hρ⟩ := h
      obtain ⟨p,rfl,hp⟩ := Hint.complete φ hρ
      exact ⟨.comp n p ρ,hp,rfl⟩
  · rintro ⟨a,h,rfl⟩
    cases a with
    | ext => exact ⟨_,WeakBoffa.NFAxiom.ext,rfl⟩
    | comp n p ρ =>
      exact ⟨_,WeakBoffa.NFAxiom.comp p.erase ⟨ρ,p.sound ρ h⟩,rfl⟩

/-! ## Closed applications to the project signatures -/

private def membershipDec (k : ℕ) : DecidableEq (RelationSymbol k) :=
  fun a b => isTrue (by cases a; cases b; rfl)

local instance bRelations (k : ℕ) : DecidableEq (BLang.Relations k) := membershipDec k

local instance bFunctions (k : ℕ) : DecidableEq (BLang.Functions k) := by
  change DecidableEq (ExactFO.Fn Empty k)
  intro a b
  exact isTrue (by
    cases a with
    | named e => exact e.elim
    | shift => cases b; rfl)

local instance nfRelations (k : ℕ) :
    DecidableEq (WeakBoffa.NFLanguage.Relations k) := membershipDec k

local instance nfFunctions (k : ℕ) :
    DecidableEq (WeakBoffa.NFLanguage.Functions k) := by
  change DecidableEq Empty
  exact fun e => e.elim

abbrev BProof := Tree BLang BName
abbrev NFProof := Tree WeakBoffa.NFLanguage NFName
abbrev InstanceProof := Tree BLang (Option BName)

def checkB (p : BProof) : Bool := check bFamily p []

def checkNF (p : NFProof) : Bool := check nfFamily p []

def checkAgainst (s : BLang.Sentence) (p : InstanceProof) : Bool :=
  check (augment bFamily s.not) p []

def checkBInstance (F : PA.Predicate) (n : ℕ) (p : InstanceProof) : Bool :=
  checkAgainst (PA.Naming.instanceOf F n) p

theorem acceptB_iff : (∃ p, checkB p = true) ↔ Ground.Derivation B [] :=
  accepts_iff bPresents []

theorem acceptNF_iff :
    (∃ p, checkNF p = true) ↔ Ground.Derivation WeakBoffa.NFTheory [] :=
  accepts_iff nfPresents []

theorem acceptAgainst_iff (s : BLang.Sentence) :
    (∃ p, checkAgainst s p = true) ↔ ProvesB s :=
  accepts_iff (presents_augment bPresents s.not) []

theorem acceptBInstance_iff (F : PA.Predicate) (n : ℕ) :
    (∃ p, checkBInstance F n p = true) ↔ ProvesB (PA.Naming.instanceOf F n) :=
  acceptAgainst_iff _

theorem noB_iff :
    (∀ p, checkB p = false) ↔ Ground.Consistent B := by
  rw [Ground.Consistent, ← acceptB_iff]
  simp

theorem noNF_iff :
    (∀ p, checkNF p = false) ↔ Ground.Consistent WeakBoffa.NFTheory := by
  rw [Ground.Consistent, ← acceptNF_iff]
  simp

end ProofCoding.Tableau
