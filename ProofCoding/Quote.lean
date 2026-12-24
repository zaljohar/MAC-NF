import ProofCoding.Num

/-!
# Quotation and the interpretation of arithmetic

The level of a variable is its position measured from the start of the
context. Appending witnesses therefore leaves older levels unchanged.
-/

namespace ProofCoding.Quote
open StrictHomogeneity
open ProofCoding.Num
open BoffaF.Obstruction

variable {n m : ℕ}

def atom : Atom Empty n → ℕ
  | .var i => vr i.val
  | .constant e => e.elim

def plain : {n : ℕ} → Fml Empty n → ℕ
  | _, .bot => fals
  | _, .equal a b => eqn (atom a) (atom b)
  | _, .mem a b => mem (atom a) (atom b)
  | _, .imp p r => imp (plain p) (plain r)
  | _, .all p => allF (plain p)

theorem quote_pure (φ : Fml Empty n) :
    quoteB (ExactFO.compileAt φ (fun i => ExactFO.v i)) = plain φ := by
  induction φ with
  | bot => rfl
  | equal a b =>
    cases a with
    | constant e => exact e.elim
    | var i =>
      cases b with
      | constant e => exact e.elim
      | var j => rfl
  | mem a b =>
    cases a with
    | constant e => exact e.elim
    | var i =>
      cases b with
      | constant e => exact e.elim
      | var j => rfl
  | imp p r hp hr => exact congrArg₂ imp hp hr
  | @all n p ih =>
    have eq : ExactFO.extend (fun i : Fin n => ExactFO.v (C := Empty) i) =
        (fun i : Fin (n+1) => ExactFO.v i) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [ExactFO.extend,Fin.lastCases_last]
      · simp only [ExactFO.extend,Fin.lastCases_castSucc]
        rfl
    rw [ExactFO.compileAt,eq]
    exact congrArg allF ih

theorem quote_sentence (φ : Fml Empty 0) :
    quoteB (ExactFO.pure φ) = plain φ := by
  have h : (Fin.elim0 : Fin 0 → ExactFO.Tm Empty 0) = (fun i => ExactFO.v i) :=
    Subsingleton.elim _ _
  rw [ExactFO.pure,h,quote_pure]

/-- Evaluate a syntactic template into numbers, retaining its level map. -/
def levels : {n : ℕ} → Fml Empty n → (Fin n → ℕ) → ℕ → ℕ
  | _, .bot, _, _ => fals
  | _, .equal a b, ρ, _ => eqn (vr (a.eval Empty.elim ρ)) (vr (b.eval Empty.elim ρ))
  | _, .mem a b, ρ, _ => mem (vr (a.eval Empty.elim ρ)) (vr (b.eval Empty.elim ρ))
  | _, .imp p r, ρ, l => imp (levels p ρ l) (levels r ρ l)
  | _, .all p, ρ, l => allF (levels p (Fin.snoc ρ l) (l+1))

theorem eval_levels (v : ℕ → ℕ) (φ : Fml Empty n) (ρ : Fin n → Expr) (l : Expr) :
    Expr.eval v (Program.atLevels φ ρ l) =
      levels φ (Expr.eval v ∘ ρ) (Expr.eval v l) := by
  induction φ generalizing l with
  | bot => rfl
  | equal a b =>
    cases a with
    | constant e => exact e.elim
    | var i =>
      cases b with
      | constant e => exact e.elim
      | var j => rfl
  | mem a b =>
    cases a with
    | constant e => exact e.elim
    | var i =>
      cases b with
      | constant e => exact e.elim
      | var j => rfl
  | imp p r hp hr => exact congrArg₂ imp (hp ρ l) (hr ρ l)
  | all p ih =>
    have step := ih (Fin.snoc ρ l) (Program.inc l)
    rw [Fin.comp_snoc] at step
    exact congrArg allF step

theorem renamed (φ : Fml Empty n) (ρ : Fin n → Fin m) :
    levels φ (Fin.val ∘ ρ) m = plain (φ.rename ρ) := by
  induction φ generalizing m with
  | bot => rfl
  | equal a b =>
    cases a with
    | constant e => exact e.elim
    | var i =>
      cases b with
      | constant e => exact e.elim
      | var j => rfl
  | mem a b =>
    cases a with
    | constant e => exact e.elim
    | var i =>
      cases b with
      | constant e => exact e.elim
      | var j => rfl
  | imp p r hp hr => exact congrArg₂ imp (hp ρ) (hr ρ)
  | @all n p ih =>
    let σ : Fin (n+1) → Fin (m+1) :=
      Fin.lastCases (Fin.last m) (fun j => (ρ j).castSucc)
    have eq : Fin.snoc (Fin.val ∘ ρ) m = Fin.val ∘ σ := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [σ]
    rw [levels,eq]
    exact congrArg allF (ih σ)

theorem rename_self (φ : Fml Empty n) : φ.rename id = φ := by
  induction φ with
  | bot => rfl
  | equal a b => cases a <;> cases b <;> rfl
  | mem a b => cases a <;> cases b <;> rfl
  | imp p r hp hr => rw [Fml.rename,hp,hr]
  | @all n p ih =>
    have e : StrictHomogeneity.extend (id : Fin n → Fin n) = id := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [Fml.rename,e,ih]

theorem pure_eval (v : ℕ → ℕ) (φ : Fml Empty 0) :
    Expr.eval v (Program.pureSentence φ) = plain φ := by
  rw [Program.pureSentence,eval_levels]
  have e : Expr.eval v ∘ (Fin.elim0 : Fin 0 → Expr) =
      Fin.val ∘ (id : Fin 0 → Fin 0) := Subsingleton.elim _ _
  rw [e]
  change levels φ (Fin.val ∘ (id : Fin 0 → Fin 0)) 0 = _
  rw [renamed,rename_self]

end ProofCoding.Quote
