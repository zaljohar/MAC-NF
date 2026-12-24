import BoffaF.Definitions
import Completeness

/-!
# First-order tableau endpoints

Use two signatures, indexed by a Boolean. The false signature is pure
membership. The true signature adds a single nullary symbol S and a
binary relation F. The only infinite axiom family is pure bounded
Separation on the Boffa side. NF is presented by the finite basis.
-/

namespace BoffaF.FO

open StrictHomogeneity StrictHomogeneity.DefinableMaps
open StrictHomogeneity.CoherentTagged StrictHomogeneity.BoundedBoffa
open FirstOrder Language

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

inductive Fn : Bool → ℕ → Type where
  | atoms : Fn true 0

inductive Rel : Bool → ℕ → Type where
  | member {b} : Rel b 2
  | link : Rel true 2

def L (b : Bool) : Language where
  Functions := Fn b
  Relations := Rel b

abbrev T (b : Bool) (n : ℕ) := (L b).Term (Empty ⊕ Fin n)
abbrev P (b : Bool) (n : ℕ) := (L b).BoundedFormula Empty n

def boffaStructure {M : Type} (E : M → M → Prop) (S : M)
    (F : M → M → Prop) : (L true).Structure M where
  funMap := fun a => by
    cases a with
    | atoms => exact fun _ => S
  RelMap := fun r => by
    cases r with
    | member => exact fun w => E (w 0) (w 1)
    | link => exact fun w => F (w 0) (w 1)

def nfStructure {M : Type} (E : M → M → Prop) : (L false).Structure M where
  funMap := fun a => by cases a
  RelMap := fun r => by
    cases r with
    | member => exact fun w => E (w 0) (w 1)

def elem (b : Bool) (M : Type) [(L b).Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := L b) Rel.member ![x,y]

def points (M : Type) [(L true).Structure M] : M :=
  Structure.funMap (L := L true) Fn.atoms Fin.elim0

def imageRel (M : Type) [(L true).Structure M] (x y : M) : Prop :=
  Structure.RelMap (L := L true) Rel.link ![x,y]

variable {b : Bool} {M : Type} {n : ℕ}

def v (i : Fin n) : T b n := .var (.inr i)
def s : T true n := .func Fn.atoms Fin.elim0
def mem (x y : T b n) : P b n := .rel Rel.member ![x,y]
def link (x y : T true n) : P true n := .rel Rel.link ![x,y]
def eql (x y : T b n) : P b n := .equal x y
def wk (x : T b n) : T b (n+1) := x.relabel (Sum.map id Fin.castSucc)

def value [(L b).Structure M] (x : T b n) (w : Fin n → M) : M :=
  x.realize (Sum.elim Empty.elim w)

def sat [(L b).Structure M] (φ : P b n) (w : Fin n → M) : Prop :=
  φ.Realize Empty.elim w

section Interpretation
variable [(L b).Structure M]

theorem val_v (i : Fin n) (w : Fin n → M) :
    value (v (b := b) i) w = w i := rfl

theorem val_wk (x : T b n) (w : Fin n → M) (a : M) :
    value (wk x) (Fin.snoc w a) = value x w := by
  unfold value wk
  rw [Term.realize_relabel]
  congr 1
  funext i
  cases i with
  | inl e => exact e.elim
  | inr i => simp [Function.comp_def]

theorem sat_mem (x y : T b n) (w : Fin n → M) :
    sat (mem x y) w ↔ elem b M (value x w) (value y w) := by
  change Structure.RelMap (L := L b) Rel.member _ ↔ _
  have h : (fun i => (![x,y] i).realize (Sum.elim Empty.elim w)) =
      ![value x w,value y w] := by
    funext i
    fin_cases i <;> rfl
  rw [h] <;> rfl

theorem sat_eq (x y : T b n) (w : Fin n → M) :
    sat (eql x y) w ↔ value x w = value y w := Iff.rfl

theorem sat_all (a : P b (n+1)) (w : Fin n → M) :
    sat a.all w ↔ ∀ x, sat a (Fin.snoc w x) := Iff.rfl

theorem sat_ex (a : P b (n+1)) (w : Fin n → M) :
    sat a.ex w ↔ ∃ x, sat a (Fin.snoc w x) := BoundedFormula.realize_ex

theorem sat_inf (a d : P b n) (w : Fin n → M) :
    sat (a ⊓ d) w ↔ sat a w ∧ sat d w := BoundedFormula.realize_inf

theorem sat_sup (a d : P b n) (w : Fin n → M) :
    sat (a ⊔ d) w ↔ sat a w ∨ sat d w := BoundedFormula.realize_sup

theorem sat_imp (a d : P b n) (w : Fin n → M) :
    sat (a.imp d) w ↔ (sat a w → sat d w) := Iff.rfl

theorem sat_iff (a d : P b n) (w : Fin n → M) :
    sat (a.iff d) w ↔ (sat a w ↔ sat d w) := BoundedFormula.realize_iff

theorem sat_not (a : P b n) (w : Fin n → M) :
    sat a.not w ↔ ¬ sat a w := Iff.rfl

theorem sent_eval (a : P b 0) :
    M ⊨ a ↔ sat a (Fin.elim0 : Fin 0 → M) := by
  rw [Sentence.Realize,Formula.Realize]
  have h : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  have k : (default : Fin 0 → M) = Fin.elim0 := Subsingleton.elim _ _
  rw [h,k] <;> rfl
end Interpretation

theorem val_s [(L true).Structure M] (w : Fin n → M) :
    value s w = points M := by
  change Structure.funMap (L := L true) Fn.atoms _ =
    Structure.funMap (L := L true) Fn.atoms Fin.elim0
  exact congrArg (Structure.funMap (L := L true) Fn.atoms) (Subsingleton.elim _ _)

theorem sat_link [(L true).Structure M] (x y : T true n) (w : Fin n → M) :
    sat (link x y) w ↔ imageRel M (value x w) (value y w) := by
  change Structure.RelMap (L := L true) Rel.link _ ↔ _
  have h : (fun i => (![x,y] i).realize (Sum.elim Empty.elim w)) =
      ![value x w,value y w] := by
    funext i
    fin_cases i <;> rfl
  rw [h] <;> rfl

def sub (a d : T b n) : P b n :=
  .all (.imp (mem (v (Fin.last n)) (wk a)) (mem (v (Fin.last n)) (wk d)))

def pair (a d t : T b n) : P b n :=
  .all ((mem (v (Fin.last n)) (wk t)).iff
    (eql (v (Fin.last n)) (wk a) ⊔ eql (v (Fin.last n)) (wk d)))

theorem sat_sub [(L b).Structure M] (a d : T b n) (w : Fin n → M) :
    sat (sub a d) w ↔ BoffaF.Sub (elem b M) (value a w) (value d w) := by
  simp only [sub,sat_all,sat_imp,sat_mem,val_v,val_wk,Fin.snoc_last,BoffaF.Sub]

theorem sat_pair [(L b).Structure M] (a d t : T b n) (w : Fin n → M) :
    sat (pair a d t) w ↔ BoffaF.Pair (elem b M) (value a w) (value d w) (value t w) := by
  simp only [pair,sat_all,sat_iff,sat_mem,sat_sup,sat_eq,val_v,val_wk,
    Fin.snoc_last,BoffaF.Pair]

/- The only way that a Separation sentence can enter is through this
translation of the original pure syntax. -/
def termOf : Atom Empty n → T true n
  | .var i => v i
  | .constant c => c.elim

def translate : {k : ℕ} → Fml Empty k → P true k
  | _, .bot => .falsum
  | _, .equal a d => eql (termOf a) (termOf d)
  | _, .mem a d => mem (termOf a) (termOf d)
  | _, .imp p q => .imp (translate p) (translate q)
  | _, .all p => .all (translate p)

theorem sat_translate [(L true).Structure M] (φ : Fml Empty n) (w : Fin n → M) :
    sat (translate φ) w ↔ φ.eval (elem true M) Empty.elim w := by
  have h {k : ℕ} (a : Atom Empty k) (ρ : Fin k → M) :
      value (termOf a) ρ = a.eval Empty.elim ρ := by
    cases a with
    | var => rfl
    | constant c => exact c.elim
  induction φ with
  | bot => rfl
  | equal a d => simp only [translate,sat_eq,h,Fml.eval]
  | mem a d => simp only [translate,sat_mem,h,Fml.eval]
  | imp p q hp hq => exact imp_congr (hp w) (hq w)
  | all p hp => exact forall_congr' (fun x => hp (Fin.snoc w x))

theorem sent_translate [(L true).Structure M] (φ : Fml Empty 0) :
    M ⊨ translate φ ↔ φ.eval (elem true M) Empty.elim Fin.elim0 :=
  (sent_eval _).trans (sat_translate _ _)

/- The finite NF axioms use the pure two-place membership symbol only. -/
def nfExt : P false 0 :=
  .all (.all (.imp
    (.all ((mem (v 2) (v 0)).iff (mem (v 2) (v 1))))
    (eql (v 0) (v 1))))

def nfStroke : P false 0 :=
  .all (.all (.ex (.all ((mem (v 3) (v 2)).iff
    (mem (v 3) (v 0) ⊓ mem (v 3) (v 1)).not))))

def nfSingleton : P false 0 :=
  .all (.ex (.all ((mem (v 2) (v 1)).iff (eql (v 2) (v 0)))))

def nfUnion : P false 0 :=
  .all (.ex (.all ((mem (v 2) (v 1)).iff
    (.ex (mem (v 3) (v 0) ⊓ mem (v 2) (v 3))))))

/-- In order, the variables are R, T, C, p, x, y, z, u, v. -/
def nfCompBody : P false 9 :=
  pair (v 4) (v 6) (v 3) ⊓
  (mem (v 7) (v 0) ⊓
  (mem (v 8) (v 1) ⊓
  (pair (v 4) (v 5) (v 7) ⊓ pair (v 5) (v 6) (v 8))))

def nfComp : P false 0 :=
  .all (.all (.ex (.all ((mem (v 3) (v 2)).iff
    nfCompBody.ex.ex.ex.ex.ex))))

def nfMeetBody : P false 5 :=
  pair (v 2) (v 3) (v 1) ⊓ (mem (v 4) (v 2) ⊓ mem (v 4) (v 3))

def nfMeet : P false 0 :=
  .ex (.all ((mem (v 1) (v 0)).iff nfMeetBody.ex.ex.ex))

def nfSentence : P false 0 :=
  nfExt ⊓ (nfStroke ⊓ (nfSingleton ⊓ (nfUnion ⊓ (nfComp ⊓ nfMeet))))

def nfTheory : (L false).Theory := {nfSentence}

def Five (E : M → M → Prop) : Prop :=
  Extensional E ∧
  (∀ a d, ∃ c, ∀ y, E y c ↔ ¬ (E y a ∧ E y d)) ∧
  (∀ a, ∃ c, ∀ y, E y c ↔ y = a) ∧
  (∀ a, ∃ c, ∀ y, E y c ↔ ∃ k, E k a ∧ E y k) ∧
  (∀ a d, ∃ c, ∀ y, E y c ↔ ∃ x z t u v',
    BoffaF.Pair E x t y ∧ E u a ∧ E v' d ∧
      BoffaF.Pair E x z u ∧ BoffaF.Pair E z t v') ∧
  (∃ j, ∀ y, E y j ↔ ∃ a d x, BoffaF.Pair E a d y ∧ E x a ∧ E x d)

theorem nf_eval [(L false).Structure M] :
    M ⊨ nfSentence ↔ Five (elem false M) := by
  rw [sent_eval]
  simp only [nfSentence,nfExt,nfStroke,nfSingleton,nfUnion,nfComp,nfCompBody,
    nfMeet,nfMeetBody,Five,Extensional,sat_all,sat_ex,sat_inf,sat_not,sat_iff,
    sat_imp,sat_pair,sat_mem,sat_eq,val_v] <;> rfl

noncomputable def makeBasis (E : M → M → Prop) (h : Five E) :
    FiveAxiomBasis.Basis M where
  mem := E
  stroke := fun a d => Classical.choose (h.2.1 a d)
  mem_stroke := fun a d => Classical.choose_spec (h.2.1 a d)
  singleton := fun a => Classical.choose (h.2.2.1 a)
  mem_singleton := fun a => Classical.choose_spec (h.2.2.1 a)
  sUnion := fun a => Classical.choose (h.2.2.2.1 a)
  mem_sUnion := fun a => Classical.choose_spec (h.2.2.2.1 a)
  ucomp := fun a d => Classical.choose (h.2.2.2.2.1 a d)
  mem_ucomp := fun a d => Classical.choose_spec (h.2.2.2.2.1 a d)
  interRel := Classical.choose h.2.2.2.2.2
  mem_interRel := Classical.choose_spec h.2.2.2.2.2

theorem nf_satisfiable : nfTheory.IsSatisfiable ↔ HasNF := by
  constructor
  · rintro ⟨D⟩
    have h := (nf_eval (M := D)).mp
      (Theory.realize_sentence_of_mem nfTheory
        (show nfSentence ∈ nfTheory from Set.mem_singleton nfSentence))
    exact ⟨D,makeBasis _ h,h.1⟩
  · rintro ⟨D,N,he⟩
    letI : Nonempty D := ⟨N.interRel⟩
    letI : (L false).Structure D := nfStructure N.mem
    have h : D ⊨ nfSentence := (nf_eval (M := D)).mpr
      ⟨he,fun a d => ⟨N.stroke a d,N.mem_stroke a d⟩,
        fun a => ⟨N.singleton a,N.mem_singleton a⟩,
        fun a => ⟨N.sUnion a,N.mem_sUnion a⟩,
        fun a d => ⟨N.ucomp a d,N.mem_ucomp a d⟩,
        N.interRel,N.mem_interRel⟩
    haveI : D ⊨ nfTheory := ⟨by
      intro φ hφ
      have hh : φ = nfSentence := Set.mem_singleton_iff.mp hφ
      exact hh.symm ▸ h⟩
    exact Theory.Model.isSatisfiable D

/- The extra sentences in the language of E, S and F. The axiom bodies
use the order of quantified arguments in BoffaF.Model. -/
def nonemptyAx : P true 0 := .ex (mem (v 0) s)

def atomsAx : P true 0 :=
  .all ((mem (v 0) s).iff (.all ((mem (v 1) (v 0)).iff (eql (v 1) (v 0)))))

def domainAx : P true 0 :=
  .all ((link (v 0) (v 1)).ex.iff (mem (v 0) s))

def codomainAx : P true 0 :=
  .all (.all (.imp (link (v 0) (v 1)) (sub (v 1) s)))

def injectAx : P true 0 :=
  .all (.all (.all (.all (.imp (link (v 0) (v 1))
    (.imp (link (v 2) (v 3)) ((eql (v 0) (v 2)).iff (eql (v 1) (v 3))))))))

def surjAx : P true 0 :=
  .all (.imp (sub (v 0) s) (.ex (link (v 1) (v 0))))

def unionBody : P true 5 :=
  mem (v 3) (v 0) ⊓ (link (v 3) (v 4) ⊓ mem (v 2) (v 4))

def unionAx : P true 0 :=
  .all (.imp (sub (v 0) s) (.ex (.all
    ((mem (v 2) (v 1)).iff unionBody.ex.ex))))

/-- Context A, D, C, c, a, b, u, v, w, x, y, z. -/
def triple : P true 12 :=
  pair (v 9) (v 10) (v 6) ⊓
    (pair (v 10) (v 11) (v 7) ⊓ pair (v 9) (v 11) (v 8))

def compBody : P true 9 :=
  mem (v 4) (v 0) ⊓
  (mem (v 5) (v 1) ⊓
  (link (v 4) (v 6) ⊓
  (link (v 5) (v 7) ⊓
  (link (v 3) (v 8) ⊓ triple.ex.ex.ex))))

def compAx : P true 0 :=
  .all (.all (.imp (sub (v 0) s) (.imp (sub (v 1) s)
    (.ex (.all ((mem (v 3) (v 2)).iff compBody.ex.ex.ex.ex.ex))))))

/-- Context J, x, y, a, b, u, v, c. -/
def overlapBody : P true 7 :=
  link (v 3) (v 5) ⊓
    (link (v 4) (v 6) ⊓ (.ex (mem (v 7) (v 5) ⊓ mem (v 7) (v 6))))

def meetBody : P true 5 :=
  link (v 1) (v 2) ⊓ (pair (v 3) (v 4) (v 2) ⊓ overlapBody.ex.ex)

def meetAx : P true 0 :=
  .ex (.all ((mem (v 1) (v 0)).iff meetBody.ex.ex.ex))

def extra : P true 0 :=
  nonemptyAx ⊓ (atomsAx ⊓ (domainAx ⊓ (codomainAx ⊓ (injectAx ⊓
    (surjAx ⊓ (unionAx ⊓ (compAx ⊓ meetAx)))))))

def Extra (E : M → M → Prop) (S : M) (F : M → M → Prop) : Prop :=
  (∃ x, E x S) ∧
  (∀ x, E x S ↔ ∀ y, E y x ↔ y = x) ∧
  (∀ x, (∃ y, F x y) ↔ E x S) ∧
  (∀ x y, F x y → BoffaF.Sub E y S) ∧
  (∀ a d c t, F a d → F c t → (a = c ↔ d = t)) ∧
  (∀ y, BoffaF.Sub E y S → ∃ x, F x y) ∧
  (∀ a, BoffaF.Sub E a S → ∃ d, ∀ y, E y d ↔ ∃ x z, E x a ∧ F x z ∧ E y z) ∧
  (∀ A D, BoffaF.Sub E A S → BoffaF.Sub E D S → ∃ C, ∀ c, E c C ↔
    ∃ a d u v' w, E a A ∧ E d D ∧ F a u ∧ F d v' ∧ F c w ∧
      ∃ x y z, BoffaF.Pair E x y u ∧ BoffaF.Pair E y z v' ∧ BoffaF.Pair E x z w) ∧
  (∃ J, ∀ x, E x J ↔ ∃ y a d, F x y ∧ BoffaF.Pair E a d y ∧
    ∃ u v', F a u ∧ F d v' ∧ ∃ c, E c u ∧ E c v')

theorem extra_eval [(L true).Structure M] :
    M ⊨ extra ↔ Extra (elem true M) (points M) (imageRel M) := by
  rw [sent_eval]
  simp only [Extra,extra,nonemptyAx,atomsAx,domainAx,codomainAx,injectAx,
    surjAx,unionAx,unionBody,compAx,compBody,triple,meetAx,meetBody,overlapBody,
    sat_all,sat_ex,sat_inf,sat_iff,sat_imp,sat_eq,sat_pair,sat_sub,sat_mem,
    sat_link,val_v,val_s] <;> rfl

def base : Set (Fml Empty 0) := MinimalPure ∪ {unionSentence}

def boffaTheory : (L true).Theory :=
  {σ | σ = extra ∨ ∃ φ ∈ base, σ = translate φ}

theorem ext_eval (E : M → M → Prop) :
    extensionalitySentence.eval E Empty.elim Fin.elim0 ↔ Extensional E := by
  exact eval_extensionality E

theorem model_base {E : M → M → Prop} {S : M} {F : M → M → Prop}
    (H : Model M E S F) (φ : Fml Empty 0) (hφ : φ ∈ base) :
    φ.eval E Empty.elim Fin.elim0 := by
  rcases hφ with h | h
  · rcases h with rfl | rfl | rfl | ⟨k,ψ,hd,rfl⟩
    · exact (ext_eval E).mpr H.ext
    · exact (eval_pairingSentence (E := E)).mpr H.pair
    · exact (eval_powerSetSentence E).mpr H.power
    · apply (eval_closeAll (E := E) (separationOpen ψ)).mpr
      intro w
      let p : Fin k → M := fun i => w i.castSucc
      have hw : Fin.snoc p (w (Fin.last k)) = w := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [p]
      have result := (eval_separationOpen (E := E) ψ p (w (Fin.last k))).mpr
        (H.sep k ψ hd (w (Fin.last k)) p)
      rw [hw] at result
      exact result
  · have hu : φ = unionSentence := Set.mem_singleton_iff.mp h
    rw [hu]
    exact (eval_unionSentence (E := E)).mpr H.union

theorem boffa_satisfiable : boffaTheory.IsSatisfiable ↔ HasBoffaF := by
  constructor
  · rintro ⟨D⟩
    let E := elem true D
    have hr {σ : (L true).Sentence} (hσ : σ ∈ boffaTheory) : D ⊨ σ :=
      Theory.realize_sentence_of_mem boffaTheory hσ
    have hb (φ : Fml Empty 0) (hφ : φ ∈ base) :
        φ.eval E Empty.elim Fin.elim0 :=
      (sent_translate (M := D) φ).mp (hr (Or.inr ⟨φ,hφ,rfl⟩))
    have hm (φ : Fml Empty 0) (hφ : φ ∈ MinimalPure) :
        φ.eval E Empty.elim Fin.elim0 := hb φ (Or.inl hφ)
    have he := (ext_eval E).mp (hm _ minimalCore.1)
    have hp := (eval_pairingSentence (E := E)).mp (hm _ minimalCore.2.1)
    have hu := (eval_unionSentence (E := E)).mp
      (hb _ (Or.inr (Set.mem_singleton unionSentence)))
    have hw := (eval_powerSetSentence E).mp (hm _ minimalCore.2.2.1)
    have hsep := boundedSeparation_of_axioms (E := E) MinimalPure minimalCore.2.2.2 hm
    obtain ⟨hn,ha,hd,hcd,hi,hs,hU,hC,hJ⟩ :=
      (extra_eval (M := D)).mp (hr (Or.inl rfl))
    exact ⟨D,E,points D,imageRel D,he,hp,hu,hw,hsep,hn,ha,hd,hcd,hi,hs,hU,hC,hJ⟩
  · rintro ⟨D,E,S,F,H⟩
    letI : Nonempty D := ⟨S⟩
    letI : (L true).Structure D := boffaStructure E S F
    haveI : D ⊨ boffaTheory := ⟨by
      intro σ hσ
      rcases hσ with rfl | ⟨φ,hφ,rfl⟩
      · exact (extra_eval (M := D)).mpr
          ⟨H.inhabited,H.atoms,H.D,H.CD,H.I,H.Surj,H.U,H.UC,H.UIRS⟩
      · exact (sent_translate (M := D) φ).mpr (model_base H φ hφ)⟩
    exact Theory.Model.isSatisfiable D

theorem nf_countable : Countable (L false).Symbols := by
  let g : Unit → (L false).Symbols := fun _ => .inr ⟨2,Rel.member⟩
  have h : Function.Surjective g := by
    rintro (⟨k,a⟩ | ⟨k,r⟩)
    · change Fn false k at a
      cases a
    · change Rel false k at r
      cases r
      exact ⟨(),rfl⟩
  exact h.countable

theorem boffa_countable : Countable (L true).Symbols := by
  let g : Option Bool → (L true).Symbols
    | none => .inl ⟨0,Fn.atoms⟩
    | some false => .inr ⟨2,Rel.member⟩
    | some true => .inr ⟨2,Rel.link⟩
  have h : Function.Surjective g := by
    rintro (⟨k,a⟩ | ⟨k,r⟩)
    · change Fn true k at a
      cases a
      exact ⟨none,rfl⟩
    · change Rel true k at r
      cases r with
      | member => exact ⟨some false,rfl⟩
      | link => exact ⟨some true,rfl⟩
  exact h.countable

/-- Both predicates refer to absence of a finite tableau derivation
in the supplied Ground calculus. -/
def ConNF : Prop := Ground.Consistent nfTheory
def ConBoffa : Prop := Ground.Consistent boffaTheory

theorem conNF_iff : ConNF ↔ HasNF := by
  letI := nf_countable
  exact (Ground.consistent_iff_satisfiable (T := nfTheory)).trans nf_satisfiable

theorem conBoffa_iff : ConBoffa ↔ HasBoffaF := by
  letI := boffa_countable
  exact (Ground.consistent_iff_satisfiable (T := boffaTheory)).trans boffa_satisfiable

theorem transfer (h : HasBoffaF ↔ HasNF) : ConBoffa ↔ ConNF :=
  conBoffa_iff.trans (h.trans conNF_iff.symm)

end BoffaF.FO
