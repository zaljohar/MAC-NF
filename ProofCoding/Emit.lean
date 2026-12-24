import ProofCoding.Graph
import ProofCoding.EmbedB
import ProofCoding.Tableau

/-!
# Emitting a numerical certificate for a named arithmetic instance

Quotation covers the object-language syntax. This file selects the actual
rules of the finite Horn program for the quoted terms, predicates, and
numerals. In particular there is no lookup table for Gödel sentences.
-/
namespace ProofCoding.Num
open BoffaF.Obstruction
open StrictHomogeneity
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- Arithmetic terms occur at many arities, but a numeral's code is
independent of the ambient context. We use the unary context here. -/
def numberCode (n : ℕ) :=
  PA.Naming.term (PA.Naming.num (α := Empty ⊕ Fin 1) n)

theorem unpair_fire (x y : ℕ) : D (unpack (Nat.pair x y) x y) := by
  unfold Nat.pair
  split
  · rename_i h
    exact fire _ (pairingMem (Program.pairingRules.get_mem ⟨0,by decide⟩))
      (inputs x y) trivial ⟨h,trivial⟩
  · rename_i h
    exact fire _ (pairingMem (Program.pairingRules.get_mem ⟨1,by decide⟩))
      (inputs x y) trivial ⟨Nat.lt_succ_of_le (Nat.le_of_not_gt h),trivial⟩

theorem numeral_fire (i : ℕ) : D (numeral i (numberCode i)) := by
  induction i with
  | zero =>
    exact fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨9,by decide⟩))
      (fun | 8 => Nat.pair 1 0 | _ => 0) ⟨unpair_fire 1 0,trivial⟩ trivial
  | succ i ih =>
    exact fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨10,by decide⟩))
      (fun | 2 => i | 8 => numberCode i | 9 => Nat.pair 2 (numberCode i) | _ => 0)
      ⟨ih,unpair_fire 2 (numberCode i),trivial⟩ trivial

theorem evalOne (v : ℕ → ℕ) (φ : Fml Empty 1) (i m : Expr) :
    Expr.eval v (Program.atLevels φ ![i] m) =
    Quote.levels φ ![Expr.eval v i] (Expr.eval v m) := by
  rw [Quote.eval_levels]
  have e : Expr.eval v ∘ ![i] = ![Expr.eval v i] := by funext a; fin_cases a; rfl
  rw [e]

theorem evalTwo (v : ℕ → ℕ) (φ : Fml Empty 2) (i j m : Expr) :
    Expr.eval v (Program.atLevels φ ![i,j] m) =
    Quote.levels φ ![Expr.eval v i,Expr.eval v j] (Expr.eval v m) := by
  rw [Quote.eval_levels]
  have e : Expr.eval v ∘ ![i,j] = ![Expr.eval v i,Expr.eval v j] := by
    funext a; fin_cases a <;> rfl
  rw [e]

theorem evalThree (v : ℕ → ℕ) (φ : Fml Empty 3) (i j l m : Expr) :
    Expr.eval v (Program.atLevels φ ![i,j,l] m) =
    Quote.levels φ ![Expr.eval v i,Expr.eval v j,Expr.eval v l] (Expr.eval v m) := by
  rw [Quote.eval_levels]
  have e : Expr.eval v ∘ ![i,j,l] = ![Expr.eval v i,Expr.eval v j,Expr.eval v l] := by
    funext a; fin_cases a <;> rfl
  rw [e]

theorem evalExNum (v : ℕ → ℕ) (m p : Expr) :
    Expr.eval v (Program.exNum m p) = exNum (Expr.eval v m) (Expr.eval v p) := by
  change exF (andF (Expr.eval v (Program.atLevels numberFormula ![m] (Program.inc m)))
    (Expr.eval v p)) = _
  rw [evalOne] <;> rfl

theorem evalAllNum (v : ℕ → ℕ) (m p : Expr) :
    Expr.eval v (Program.allNum m p) = allNum (Expr.eval v m) (Expr.eval v p) := by
  change allF (imp (Expr.eval v (Program.atLevels numberFormula ![m] (Program.inc m)))
    (Expr.eval v p)) = _
  rw [evalOne] <;> rfl

theorem evalSuc (v : ℕ → ℕ) (m i p : Expr) :
    Expr.eval v (Program.sucGraph m i p) =
      sucGraph (Expr.eval v m) (Expr.eval v i) (Expr.eval v p) := by
  rw [Program.sucGraph,evalExNum]
  change exNum _ (andF (Expr.eval v p)
    (Expr.eval v (Program.atLevels PA.Translation.succF ![m,i] (Program.inc m)))) = _
  rw [evalTwo] <;> rfl

theorem evalBin (v : ℕ → ℕ) (op : Fml Empty 3) (m i p r : Expr) :
    Expr.eval v (Program.binaryGraph op m i p r) =
      binaryGraph op (Expr.eval v m) (Expr.eval v i) (Expr.eval v p) (Expr.eval v r) := by
  rw [Program.binaryGraph,evalExNum,evalExNum]
  change exNum _ (exNum _ (andF (Expr.eval v p) (andF (Expr.eval v r)
    (Expr.eval v (Program.atLevels op ![m,Program.inc m,i] (Program.inc (Program.inc m))))))) = _
  rw [evalThree] <;> rfl

theorem evalEqGraph (v : ℕ → ℕ) (m p r : Expr) :
    Expr.eval v (Program.eqGraph m p r) =
      eqGraph (Expr.eval v m) (Expr.eval v p) (Expr.eval v r) := by
  rw [Program.eqGraph,evalExNum] <;> rfl

theorem evalNeg (v : ℕ → ℕ) (p r : Expr) :
    Expr.eval v (Program.negInstance p r) = negInstance (Expr.eval v p) (Expr.eval v r) := by
  let x := Program.eqn (Program.vr (Program.k 0)) (Program.vr (Program.k 1))
  change neg (Expr.eval v (Program.allNum (Program.k 0) (Program.neg
    (Program.andF (Program.eqGraph (Program.k 1) x r) (Program.neg p))))) = _
  rw [evalAllNum]
  change neg (allNum 0 (neg (andF (Expr.eval v (Program.eqGraph (Program.k 1) x r))
    (neg (Expr.eval v p))))) = _
  rw [evalEqGraph] <;> rfl

private def sub (m x i j p r a b : ℕ) : ℕ → ℕ
  | 0 => m
  | 1 => x
  | 2 => i
  | 3 => j
  | 4 => p
  | 5 => r
  | 6 => a
  | 7 => b
  | _ => 0

theorem emitVar (m i j : ℕ) (lt : j < m) :
    D (graphT m (Nat.pair 0 j) i (eqn (vr j) (vr i))) :=
  fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨0,by decide⟩))
    (sub m (Nat.pair 0 j) i j 0 0 0 0) ⟨unpair_fire 0 j,trivial⟩ ⟨lt,trivial⟩

theorem emitZero (m i : ℕ) :
    D (graphT m (Nat.pair 1 0) i (Quote.levels PA.Translation.emptyF ![i] m)) := by
  let v := sub m (Nat.pair 1 0) i 0 0 0 0 0
  have h := fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨1,by decide⟩))
    v ⟨unpair_fire 1 0,trivial⟩ trivial
  change D (graphT m (Nat.pair 1 0) i (Expr.eval v
    (Program.atLevels PA.Translation.emptyF ![Program.q 2] (Program.q 0)))) at h
  rw [evalOne] at h
  exact h

theorem emitSucc {m i j p : ℕ} (h : D (graphT (m+1) j m p)) :
    D (graphT m (Nat.pair 2 j) i (sucGraph m i p)) := by
  let v := sub m (Nat.pair 2 j) i j p 0 0 0
  have t := fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨2,by decide⟩))
    v ⟨unpair_fire 2 j,h,trivial⟩ trivial
  change D (graphT m (Nat.pair 2 j) i (Expr.eval v
    (Program.sucGraph (Program.q 0) (Program.q 2) (Program.q 4)))) at t
  rw [evalSuc] at t
  exact t

theorem emitPlus {m i a b p r : ℕ} (h : D (graphT (m+1+1) a m p))
    (g : D (graphT (m+1+1) b (m+1) r)) :
    D (graphT m (Nat.pair 3 (Nat.pair a b)) i (binaryGraph PA.Translation.plusF m i p r)) := by
  let v := sub m (Nat.pair 3 (Nat.pair a b)) i (Nat.pair a b) p r a b
  have t := fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨3,by decide⟩))
    v ⟨unpair_fire 3 (Nat.pair a b),unpair_fire a b,h,g,trivial⟩ trivial
  change D (graphT m (Nat.pair 3 (Nat.pair a b)) i (Expr.eval v
    (Program.binaryGraph PA.Translation.plusF (Program.q 0) (Program.q 2)
      (Program.q 4) (Program.q 5)))) at t
  rw [evalBin] at t
  exact t

theorem emitTimes {m i a b p r : ℕ} (h : D (graphT (m+1+1) a m p))
    (g : D (graphT (m+1+1) b (m+1) r)) :
    D (graphT m (Nat.pair 4 (Nat.pair a b)) i (binaryGraph PA.Translation.timesF m i p r)) := by
  let v := sub m (Nat.pair 4 (Nat.pair a b)) i (Nat.pair a b) p r a b
  have t := fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨4,by decide⟩))
    v ⟨unpair_fire 4 (Nat.pair a b),unpair_fire a b,h,g,trivial⟩ trivial
  change D (graphT m (Nat.pair 4 (Nat.pair a b)) i (Expr.eval v
    (Program.binaryGraph PA.Translation.timesF (Program.q 0) (Program.q 2)
      (Program.q 4) (Program.q 5)))) at t
  rw [evalBin] at t
  exact t

theorem emitBot (m : ℕ) : D (graphF m (Nat.pair 0 0) fals) :=
  fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨5,by decide⟩))
    (inputs m (Nat.pair 0 0)) ⟨unpair_fire 0 0,trivial⟩ trivial

theorem emitEqual {m a b p r : ℕ} (h : D (graphT (m+1) a m p))
    (g : D (graphT (m+1) b m r)) :
    D (graphF m (Nat.pair 1 (Nat.pair a b)) (eqGraph m p r)) := by
  let v := sub m (Nat.pair 1 (Nat.pair a b)) 0 (Nat.pair a b) p r a b
  have t := fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨6,by decide⟩))
    v ⟨unpair_fire 1 (Nat.pair a b),unpair_fire a b,h,g,trivial⟩ trivial
  change D (graphF m (Nat.pair 1 (Nat.pair a b)) (Expr.eval v
    (Program.eqGraph (Program.q 0) (Program.q 4) (Program.q 5)))) at t
  rw [evalEqGraph] at t
  exact t

theorem emitImp {m a b p r : ℕ} (h : D (graphF m a p)) (g : D (graphF m b r)) :
    D (graphF m (Nat.pair 2 (Nat.pair a b)) (imp p r)) :=
  fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨7,by decide⟩))
    (sub m (Nat.pair 2 (Nat.pair a b)) 0 (Nat.pair a b) p r a b)
    ⟨unpair_fire 2 (Nat.pair a b),unpair_fire a b,h,g,trivial⟩ trivial

theorem emitAll {m j p : ℕ} (h : D (graphF (m+1) j p)) :
    D (graphF m (Nat.pair 3 j) (allNum m p)) := by
  let v := sub m (Nat.pair 3 j) 0 j p 0 0 0
  have t := fire _ (interpretationMem (Program.interpretationRules.get_mem ⟨8,by decide⟩))
    v ⟨unpair_fire 3 j,h,trivial⟩ trivial
  change D (graphF m (Nat.pair 3 j) (Expr.eval v
    (Program.allNum (Program.q 0) (Program.q 4)))) at t
  rw [evalAllNum] at t
  exact t

theorem TG.emit {m x i p : ℕ} (h : TG m x i p) : D (graphT m x i p) := by
  induction h with
  | var lt => exact emitVar _ _ _ lt
  | zero => exact emitZero _ _
  | succ _ ih => exact emitSucc ih
  | plus _ _ ih ik => exact emitPlus ih ik
  | times _ _ ih ik => exact emitTimes ih ik

theorem FG.emit {m x p : ℕ} (h : FG m x p) : D (graphF m x p) := by
  induction h with
  | bot => exact emitBot _
  | equal h k => exact emitEqual h.emit k.emit
  | imp _ _ ih ik => exact emitImp ih ik
  | all _ ih => exact emitAll ih

theorem emitQuery {a n t p r : ℕ} (h : D (graphF 1 a p)) (hn : D (numeral n t))
    (ht : D (graphT 2 t 1 r)) (hg : D (closes (negInstance p r) 0)) : D (solves a n) := by
  let v : ℕ → ℕ := fun | 0 => a | 1 => n | 2 => t | 3 => p | 4 => r | _ => 0
  have eq : Expr.eval v (Program.negInstance (Program.q 3) (Program.q 4)) =
      negInstance p r := evalNeg v _ _
  rw [← eq] at hg
  exact fire _ (queryMem (Program.queryRules.get_mem ⟨1,by decide⟩))
    v ⟨h,hn,ht,hg,trivial⟩ trivial

theorem emit_instance (F : PA.Predicate) (n : ℕ)
    (h : ProvesB (PA.Naming.instanceOf F n)) : D (solves (PA.Naming.code F) n) := by
  obtain ⟨r,ht,e⟩ := instance_graph F n
  have g := EmbedB.forward (extra := (PA.Naming.instanceOf F n).not) h
  rw [e] at g
  exact emitQuery (formula_graph F).emit (numeral_fire n) ht.emit g

end ProofCoding.Num
