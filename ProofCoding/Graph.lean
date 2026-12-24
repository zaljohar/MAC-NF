import ProofCoding.Quote

/-!
# Graphs of the syntactic interpretation of arithmetic

The two judgements use the existing arithmetic names. The output of a
term judgement is a set-theoretic formula asserting that the term denotes
the object at the given level. All the inputs and outputs are numbers.
The uniqueness lemmas apply even before an input has been decoded.
-/
namespace ProofCoding.Num
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def isNum (i m : ℕ) := Quote.levels numberFormula ![i] m
def exNum (m p : ℕ) := exF (andF (isNum m (m+1)) p)
def allNum (m p : ℕ) := allF (imp (isNum m (m+1)) p)
def sucGraph (m i p : ℕ) :=
  exNum m (andF p (Quote.levels PA.Translation.succF ![m,i] (m+1)))
def binaryGraph (op : Fml Empty 3) (m i p r : ℕ) :=
  exNum m (exNum (m+1) (andF p
    (andF r (Quote.levels op ![m,m+1,i] (m+1+1)))))
def eqGraph (m p r : ℕ) := exNum m (andF p r)
def negInstance (body valueGraph : ℕ) :=
  let test := eqGraph 1 (eqn (vr 0) (vr 1)) valueGraph
  neg (allNum 0 (neg (andF test (neg body))))

inductive TG : ℕ → ℕ → ℕ → ℕ → Prop where
  | var {m i j} (lt : j < m) :
      TG m (Nat.pair 0 j) i (eqn (vr j) (vr i))
  | zero {m i} :
      TG m (Nat.pair 1 0) i (Quote.levels PA.Translation.emptyF ![i] m)
  | succ {m i j p} (h : TG (m+1) j m p) :
      TG m (Nat.pair 2 j) i (sucGraph m i p)
  | plus {m i a b p r} (h : TG (m+1+1) a m p) (k : TG (m+1+1) b (m+1) r) :
      TG m (Nat.pair 3 (Nat.pair a b)) i (binaryGraph PA.Translation.plusF m i p r)
  | times {m i a b p r} (h : TG (m+1+1) a m p) (k : TG (m+1+1) b (m+1) r) :
      TG m (Nat.pair 4 (Nat.pair a b)) i (binaryGraph PA.Translation.timesF m i p r)

inductive FG : ℕ → ℕ → ℕ → Prop where
  | bot {m} : FG m (Nat.pair 0 0) fals
  | equal {m a b p r} (h : TG (m+1) a m p) (k : TG (m+1) b m r) :
      FG m (Nat.pair 1 (Nat.pair a b)) (eqGraph m p r)
  | imp {m a b p r} (h : FG m a p) (k : FG m b r) :
      FG m (Nat.pair 2 (Nat.pair a b)) (Num.imp p r)
  | all {m j p} (h : FG (m+1) j p) :
      FG m (Nat.pair 3 j) (allNum m p)

private theorem tg_func {m x i p} (h : TG m x i p) :
    ∀ {y r}, TG m y i r → x = y → p = r := by
  induction h with
  | var lt =>
    intro y r k e
    cases k with
    | var _ => rw [(Nat.pair_eq_pair.mp e).2]
    | _ => simp [Nat.pair_eq_pair] at e
  | zero =>
    intro y r k e
    cases k with
    | zero => rfl
    | _ => simp [Nat.pair_eq_pair] at e
  | succ _ ih =>
    intro y r k e
    cases k with
    | succ a => rw [ih a (Nat.pair_eq_pair.mp e).2]
    | _ => simp [Nat.pair_eq_pair] at e
  | plus _ _ ih ik =>
    intro y r k e
    cases k with
    | plus u v =>
      have eq := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2
      rw [ih u eq.1,ik v eq.2]
    | _ => simp [Nat.pair_eq_pair] at e
  | times _ _ ih ik =>
    intro y r k e
    cases k with
    | times u v =>
      have eq := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2
      rw [ih u eq.1,ik v eq.2]
    | _ => simp [Nat.pair_eq_pair] at e

theorem TG.unique {m x i p r} (h : TG m x i p) (k : TG m x i r) : p = r :=
  tg_func h k rfl

private theorem fg_func {m x p} (h : FG m x p) :
    ∀ {y r}, FG m y r → x = y → p = r := by
  induction h with
  | bot =>
    intro y r k e
    cases k with
    | bot => rfl
    | _ => simp [Nat.pair_eq_pair] at e
  | equal a b =>
    intro y r k e
    cases k with
    | equal u v =>
      have eq := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2
      rw [tg_func a u eq.1,tg_func b v eq.2]
    | _ => simp [Nat.pair_eq_pair] at e
  | imp _ _ ih ik =>
    intro y r k e
    cases k with
    | imp u v =>
      have eq := Nat.pair_eq_pair.mp (Nat.pair_eq_pair.mp e).2
      rw [ih u eq.1,ik v eq.2]
    | _ => simp [Nat.pair_eq_pair] at e
  | all _ ih =>
    intro y r k e
    cases k with
    | all a => rw [ih a (Nat.pair_eq_pair.mp e).2]
    | _ => simp [Nat.pair_eq_pair] at e

theorem FG.unique {m x p r} (h : FG m x p) (k : FG m x r) : p = r :=
  fg_func h k rfl

variable {n m : ℕ}

private theorem plain_conj (p r : Fml Empty n) :
    Quote.plain (p.conj r) = andF (Quote.plain p) (Quote.plain r) := rfl

private theorem shifted_num (m : ℕ) :
    Quote.plain (numberFormula.rename (fun _ => Fin.last m)) = isNum m (m+1) := by
  rw [← Quote.renamed]
  have e : Fin.val ∘ (fun _ : Fin 1 => Fin.last m) = ![m] := by
    funext j
    fin_cases j
    rfl
  rw [e] <;> rfl

private theorem plain_ex (p : Fml Empty (m+1)) :
    Quote.plain (PA.Translation.exNat p) = exNum m (Quote.plain p) := by
  change exF (andF (Quote.plain (numberFormula.rename (fun _ => Fin.last m)))
    (Quote.plain p)) = _
  rw [shifted_num] <;> rfl

private theorem plain_all (p : Fml Empty (m+1)) :
    Quote.plain (PA.Translation.allNat p) = allNum m (Quote.plain p) := by
  change allF (imp (Quote.plain (numberFormula.rename (fun _ => Fin.last m)))
    (Quote.plain p)) = _
  rw [shifted_num] <;> rfl

private theorem plain_unary (t : PA.Translation.Expr n) (ρ : Fin n → Fin m) (k : Fin m) :
    Quote.plain (PA.Translation.unaryF t _ ρ k) =
      sucGraph m k.val (Quote.plain (t _ (Fin.castSucc ∘ ρ) (Fin.last m))) := by
  unfold PA.Translation.unaryF
  rw [plain_ex,plain_conj,← Quote.renamed]
  have e : Fin.val ∘ (![Fin.last m,k.castSucc] : Fin 2 → Fin (m+1)) = ![m,k.val] := by
    funext j
    fin_cases j <;> rfl
  rw [e] <;> rfl

private theorem plain_binary (op : Fml Empty 3) (t u : PA.Translation.Expr n)
    (ρ : Fin n → Fin m) (k : Fin m) :
    Quote.plain (PA.Translation.binaryF op t u _ ρ k) =
      binaryGraph op m k.val
        (Quote.plain (t _ (fun j => (ρ j).castSucc.castSucc) (Fin.last m).castSucc))
        (Quote.plain (u _ (fun j => (ρ j).castSucc.castSucc) (Fin.last (m+1)))) := by
  dsimp only [PA.Translation.binaryF]
  rw [plain_ex,plain_ex,plain_conj,plain_conj,← Quote.renamed]
  have e : Fin.val ∘ (![ (Fin.last m).castSucc, Fin.last (m+1),
      k.castSucc.castSucc] : Fin 3 → Fin (m+1+1)) = ![m,m+1,k.val] := by
    funext j
    fin_cases j <;> rfl
  rw [e] <;> rfl

/-- Renamings used in the term graph may append levels but preserve
the original variables' numbers. -/
theorem term_graph (t : PA.lang.Term (Empty ⊕ Fin n)) (ρ : Fin n → Fin m) (k : Fin m)
    (h : ∀ j, (ρ j).val = j.val) :
    TG m (PA.Naming.term t) k.val (Quote.plain (PA.Translation.term t _ ρ k)) := by
  induction t generalizing m with
  | var a =>
    cases a with
    | inl x => exact x.elim
    | inr j =>
      change TG m (Nat.pair 0 j.val) k.val (eqn (vr (ρ j).val) (vr k.val))
      rw [h j]
      exact TG.var (by rw [← h j]; exact (ρ j).isLt)
  | func f ts ih =>
    cases f with
    | zero =>
      change TG m (Nat.pair 1 0) k.val (Quote.plain (PA.Translation.emptyF.rename ![k]))
      rw [← Quote.renamed]
      have e : Fin.val ∘ (![k] : Fin 1 → Fin m) = ![k.val] := by
        funext j
        fin_cases j
        rfl
      rw [e]
      exact TG.zero
    | succ =>
      rw [PA.Translation.term,PA.Translation.applyFn,plain_unary]
      exact TG.succ (ih 0 (Fin.castSucc ∘ ρ) (Fin.last m) (fun j => h j))
    | plus =>
      rw [PA.Translation.term,PA.Translation.applyFn,plain_binary]
      exact TG.plus
        (ih 0 (fun j => (ρ j).castSucc.castSucc) (Fin.last m).castSucc (fun j => h j))
        (ih 1 (fun j => (ρ j).castSucc.castSucc) (Fin.last (m+1)) (fun j => h j))
    | times =>
      rw [PA.Translation.term,PA.Translation.applyFn,plain_binary]
      exact TG.times
        (ih 0 (fun j => (ρ j).castSucc.castSucc) (Fin.last m).castSucc (fun j => h j))
        (ih 1 (fun j => (ρ j).castSucc.castSucc) (Fin.last (m+1)) (fun j => h j))

private theorem plain_equal (a b : PA.lang.Term (Empty ⊕ Fin m)) :
    Quote.plain (PA.Translation.formula (.equal a b)) =
      eqGraph m (Quote.plain (PA.Translation.term a _ Fin.castSucc (Fin.last m)))
        (Quote.plain (PA.Translation.term b _ Fin.castSucc (Fin.last m))) := by
  rw [PA.Translation.formula,plain_ex,plain_conj] <;> rfl

theorem formula_graph_aux (p : PA.lang.BoundedFormula Empty m) :
    FG m (PA.Naming.code p) (Quote.plain (PA.Translation.formula p)) := by
  induction p with
  | falsum => exact FG.bot
  | @equal m a b =>
    rw [plain_equal]
    exact FG.equal (term_graph a Fin.castSucc (Fin.last m) (fun _ => rfl))
      (term_graph b Fin.castSucc (Fin.last m) (fun _ => rfl))
  | rel r _ => exact Empty.elim r
  | imp _ _ ih ik => exact FG.imp ih ik
  | all p ih =>
    rw [PA.Translation.formula,plain_all]
    exact FG.all ih

theorem formula_graph (F : PA.Predicate) :
    FG 1 (PA.Naming.code F) (Quote.plain (PA.interpret F)) :=
  formula_graph_aux F

private theorem base_num : Quote.plain numberFormula = isNum 0 1 := by
  have h := Quote.renamed numberFormula (id : Fin 1 → Fin 1)
  have e : Fin.val ∘ (id : Fin 1 → Fin 1) = ![0] := by
    funext i
    fin_cases i
    rfl
  rw [e,Quote.rename_self] at h
  exact h.symm

private theorem negated_con (p : Fml Empty 1) :
    quoteB (conSentence p).not = neg (allNum 0 (neg (Quote.plain p))) := by
  change neg (quoteB (ExactFO.pure (C := Empty) (.all (.imp numberFormula p.neg)))) = _
  rw [Quote.quote_sentence]
  change neg (allF (imp (Quote.plain numberFormula) (neg (Quote.plain p)))) = _
  rw [base_num] <;> rfl

theorem instance_graph (F : PA.Predicate) (n : ℕ) :
    ∃ p, TG 2 (PA.Naming.term (PA.Naming.num (α := Empty ⊕ Fin 1) n)) 1 p ∧
      quoteB (PA.Naming.instanceOf F n).not = negInstance (Quote.plain (PA.interpret F)) p := by
  let t := PA.Naming.num (α := Empty ⊕ Fin 1) n
  refine ⟨_, term_graph t Fin.castSucc (Fin.last 1) (fun _ => rfl), ?_⟩
  rw [PA.Naming.instanceOf,negated_con]
  change neg (allNum 0 (neg (andF
    (Quote.plain (PA.Translation.formula (.equal (.var (.inr 0)) t)))
    (neg (Quote.plain (PA.interpret F)))))) = _
  rw [plain_equal] <;> rfl

end ProofCoding.Num
