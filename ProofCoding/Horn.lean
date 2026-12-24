import ProofCoding.Bounded

/-!
# Arithmetic checking of a finite Horn derivation

Registers 0 and 1 are the arguments of a query, 2 the proposed proof
bound, 3 and 4 the beta parameters, 5 the final line, 6 the current line
and 7 an earlier line. Rule variables start at 8. Every bound is part of
the formula, including the bounds on local rule substitutions.
-/

namespace ProofCoding
open FirstOrder Language
open BoffaF.Obstruction.PA BoffaF.Obstruction.PA.Macro

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Horn

def substitute (s : ℕ → Expr) : Expr → Expr
  | .var i => s i
  | .lit n => .lit n
  | .pair x y => .pair (substitute s x) (substitute s y)
  | .add x y => .add (substitute s x) (substitute s y)
  | .mul x y => .mul (substitute s x) (substitute s y)

theorem subst_eval (s : ℕ → Expr) (v : ℕ → ℕ) (e : Expr) :
    Expr.eval v (substitute s e) = Expr.eval (fun i => Expr.eval v (s i)) e := by
  induction e <;> simp only [substitute,Expr.eval, *]

def localTerm : Expr → Expr := substitute (fun i => .var (8+i))
def values (v : ℕ → ℕ) (i : ℕ) : ℕ := v (8+i)

theorem local_eval (v : ℕ → ℕ) (e : Expr) :
    Expr.eval v (localTerm e) = Expr.eval (values v) e :=
  subst_eval _ v e

theorem values_update (v : ℕ → ℕ) (j : ℕ) :
    values (Function.update v 7 j) = values v := by
  funext i
  exact Function.update_of_ne (by omega : 8 + i ≠ 7) _ _

def queryTerm : Expr → Expr :=
  substitute (fun i => if i = 0 then .var 0 else if i = 1 then .var 1 else .lit 0)

theorem query_eval (v : ℕ → ℕ) (e : Expr) :
    Expr.eval v (queryTerm e) = Expr.eval (inputs (v 0) (v 1)) e := by
  rw [queryTerm,subst_eval]
  congr 1
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | k+2 => simp [inputs,Expr.eval]

def every {α : Type} (f : α → Code) : List α → Code
  | [] => Code.bot.neg
  | x :: xs => (f x).conj (every f xs)

def someRule (f : Rule → Code) : List Rule → Code
  | [] => .bot
  | x :: xs => (f x).disj (someRule f xs)

theorem eval_every {α : Type} (f : α → Code) (xs : List α) (v : ℕ → ℕ) :
    Code.eval v (every f xs) ↔ ∀ x ∈ xs, Code.eval v (f x) := by
  induction xs with
  | nil => simp [every,Code.eval_neg,Code.eval]
  | cons x xs ih =>
    rw [every,Code.eval_conj,ih]
    constructor
    · rintro ⟨h,t⟩ u hu
      rcases List.mem_cons.mp hu with rfl | h'
      · exact h
      · exact t u h'
    · exact fun h => ⟨h _ List.mem_cons_self, fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem eval_some (f : Rule → Code) (rs : List Rule) (v : ℕ → ℕ) :
    Code.eval v (someRule f rs) ↔ ∃ r ∈ rs, Code.eval v (f r) := by
  induction rs with
  | nil => simp [someRule,Code.eval]
  | cons r rs ih =>
    rw [someRule,Code.eval_disj,ih]
    constructor
    · rintro (h | ⟨u,hu,h⟩)
      · exact ⟨r,List.mem_cons_self,h⟩
      · exact ⟨u,List.mem_cons_of_mem _ hu,h⟩
    · rintro ⟨u,hu,h⟩
      rcases List.mem_cons.mp hu with rfl | h'
      · exact Or.inl h
      · exact Or.inr ⟨u,h',h⟩

/-- A premise requires a strictly earlier matching row. -/
def previous (e : Expr) : Code :=
  .ex 7 (.var 6) (.conj (.lt (.var 7) (.var 6))
    (.row (.var 3) (.var 4) (.var 7) (localTerm e)))

theorem previous_iff (v : ℕ → ℕ) (e : Expr) :
    Code.eval v (previous e) ↔
      ∃ j, j < v 6 ∧ beta (v 3) (v 4) j = Expr.eval (values v) e := by
  rw [previous,Code.eval_ex]
  apply exists_congr
  intro j
  simp only [Code.eval_conj,Code.eval,Expr.eval,local_eval,values_update,
    Function.update_self, Function.update_of_ne (by decide : (6 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (4 : ℕ) ≠ 7)]
  exact ⟨fun h => h.2,fun h => ⟨h.1.le,h⟩⟩

def applyRule (r : Rule) : Code :=
  .conj (.row (.var 3) (.var 4) (.var 6) (localTerm r.head))
    (.conj (every (fun t : Expr × Expr => .lt (localTerm t.1) (localTerm t.2)) r.tests)
      (every previous r.body))

def seen (v : ℕ → ℕ) (e : ℕ) : Prop :=
  ∃ j, j < v 6 ∧ beta (v 3) (v 4) j = e

theorem applyRule_iff (v : ℕ → ℕ) (r : Rule) :
    Code.eval v (applyRule r) ↔ r.Fires (values v) (beta (v 3) (v 4) (v 6)) (seen v) := by
  simp only [applyRule, Code.eval_conj, eval_every, previous_iff, Code.eval, Expr.eval,
    local_eval, Rule.Fires, seen]
  exact and_congr eq_comm Iff.rfl

def allocate : List ℕ → Code → Code
  | [], c => c
  | i :: is, c => .ex (8+i) (.var 2) (allocate is c)

/-- Duplicated occurrences simply rebind the slot. The last value must
satisfy the same bound as the first one. -/
theorem allocate_iff (is : List ℕ) (c : Code) (v : ℕ → ℕ) :
    Code.eval v (allocate is c) ↔ ∃ u : ℕ → ℕ,
      (∀ k, k < 8 → u k = v k) ∧
      (∀ k ∈ is, u (8+k) ≤ v 2) ∧
      (∀ k ∉ is, u (8+k) = v (8+k)) ∧ Code.eval u c := by
  induction is generalizing v with
  | nil =>
    rw [allocate]
    constructor
    · exact fun h => ⟨v,fun _ _ => rfl,by simp,fun _ _ => rfl,h⟩
    · rintro ⟨u,low,_,high,h⟩
      have e : u = v := by
        funext k
        by_cases lt : k < 8
        · exact low k lt
        · have hw := high (k-8) (by simp)
          rwa [show 8 + (k-8) = k by omega] at hw
      exact e ▸ h
  | cons i is ih =>
    rw [allocate, Code.eval_ex, Expr.eval]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨u,low,bs,high,hc⟩ := (ih _).mp h
      have eq2 : Function.update v (8+i) x 2 = v 2 :=
        Function.update_of_ne (by omega) _ _
      refine ⟨u,?_,?_,?_,hc⟩
      · exact fun k hk => (low k hk).trans (Function.update_of_ne (by omega) _ _)
      · intro k hk
        by_cases hin : k ∈ is
        · exact (bs k hin).trans_eq eq2
        · have eq : k = i := (List.mem_cons.mp hk).resolve_right hin
          subst k
          rw [high i hin,Function.update_self]
          exact hx
      · intro k hk
        have ne : k ≠ i := fun eq => hk (List.mem_cons.mpr (.inl eq))
        have hn : k ∉ is := fun m => hk (List.mem_cons.mpr (.inr m))
        exact (high k hn).trans (Function.update_of_ne (by omega) _ _)
    · rintro ⟨u,low,bs,high,hc⟩
      refine ⟨u (8+i),bs i List.mem_cons_self,(ih _).mpr ⟨u,?_,?_,?_,hc⟩⟩
      · intro k hk
        rw [Function.update_of_ne (by omega : k ≠ 8+i), low k hk]
      · intro k hk
        rw [Function.update_of_ne (by omega : 2 ≠ 8+i)]
        exact bs k (List.mem_cons_of_mem _ hk)
      · intro k hk
        by_cases eq : k = i
        · subst k
          rw [Function.update_self]
        · rw [Function.update_of_ne (by omega : 8+k ≠ 8+i)]
          exact high k (by simp [eq,hk])

def firing (r : Rule) : Code := allocate r.vars (applyRule r)

theorem firing_iff (v : ℕ → ℕ) (r : Rule) :
    Code.eval v (firing r) ↔ ∃ w : ℕ → ℕ, (∀ k ∈ r.vars, w k ≤ v 2) ∧
      r.Fires w (beta (v 3) (v 4) (v 6)) (seen v) := by
  rw [firing,allocate_iff]
  have fires (u : ℕ → ℕ) (low : ∀ k, k < 8 → u k = v k) :
      Code.eval u (applyRule r) ↔
        r.Fires (values u) (beta (v 3) (v 4) (v 6)) (seen v) := by
    rw [applyRule_iff]
    unfold seen
    rw [low 3 (by decide),low 4 (by decide),low 6 (by decide)]
  constructor
  · rintro ⟨u,low,bs,_,h⟩
    exact ⟨values u,bs,(fires u low).mp h⟩
  · rintro ⟨w,bs,h⟩
    let u : ℕ → ℕ := fun k => if k-8 ∈ r.vars ∧ 8 ≤ k then w (k-8) else v k
    have low (k : ℕ) (lt : k < 8) : u k = v k := by simp [u,not_le.mpr lt]
    have same (k : ℕ) (hk : k ∈ r.vars) : values u k = w k := by
      simp [values,u,hk]
    refine ⟨u,low,fun k hk => (same k hk).trans_le (bs k hk),?_,(fires u low).mpr ?_⟩
    · intro k hk
      simp [u,hk]
    · exact (r.fires_congr same _ _).mpr h

def stepCode (rules : List Rule) : Code := someRule firing rules

theorem step_iff (rules : List Rule) (v : ℕ → ℕ) :
    Code.eval v (stepCode rules) ↔ BoundedStep rules (v 2)
      (beta (v 3) (v 4) (v 6)) (seen v) := by
  rw [stepCode,eval_some]
  apply exists_congr
  intro r
  exact and_congr Iff.rfl (firing_iff v r)

def program (rules : List Rule) (query : Expr) : Code :=
  .ex 3 (.var 2) (.ex 4 (.var 2) (.ex 5 (.var 2)
    (.conj (.row (.var 3) (.var 4) (.var 5) (queryTerm query))
      (.all 6 (.var 5) (stepCode rules)))))

theorem program_iff (rules : List Rule) (query : Expr) (v : ℕ → ℕ) :
    Code.eval v (program rules query) ↔
      Certificate rules (Expr.eval (inputs (v 0) (v 1)) query) (v 2) := by
  simp [program,Code.eval_ex,Code.eval_conj,Code.eval,Expr.eval,query_eval,
    step_iff,seen,Certificate,Function.update_apply]
  rfl

end Horn

/-- Arithmetic predicate on a bound for a proof of one fixed fact. -/
def check (rules : List Rule) (goal : ℕ) : Predicate :=
  Build.compile (Horn.program rules (.lit goal))
    (fun i => if i = 2 then .var (.inr 0) else z)

/-- A two-input arithmetic verifier. The third argument bounds the whole
certificate. All unused variables in the query are interpreted as zero. -/
def checker (rules : List Rule) (query : Expr) : Checker :=
  Build.compile (Horn.program rules query) (fun i =>
    if i = 0 then .var (.inl 0) else
    if i = 1 then .var (.inl 1) else
    if i = 2 then .var (.inl 2) else z)

theorem check_bounded (rules : List Rule) (goal : ℕ) :
    BoundedMatrix (check rules goal) :=
  Build.bounded _ _

theorem checker_bounded (rules : List Rule) (query : Expr) :
    BoundedMatrix (checker rules query) :=
  Build.bounded _ _

theorem check_iff (rules : List Rule) (goal p : ℕ) :
    standard (check rules goal) p ↔ Certificate rules goal p := by
  unfold standard check
  rw [Build.compile_iff,Horn.program_iff]
  rfl

theorem checker_eval (rules : List Rule) (query : Expr) (x y p : ℕ) :
    (checker rules query).Realize ![x,y,p] ↔
      Certificate rules (Expr.eval (inputs x y) query) p := by
  unfold Formula.Realize
  rw [checker,Build.compile_iff,Horn.program_iff]
  rfl

theorem accepts_iff (rules : List Rule) (goal : ℕ) :
    (∃ p : ℕ, standard (check rules goal) p) ↔ Derives rules goal := by
  rw [← certificate_iff]
  exact exists_congr (fun p => check_iff rules goal p)

theorem checker_iff (rules : List Rule) (query : Expr) (x y : ℕ) :
    (∃ p : ℕ, (checker rules query).Realize ![x,y,p]) ↔
      Derives rules (Expr.eval (inputs x y) query) := by
  rw [← certificate_iff]
  exact exists_congr (fun p => checker_eval rules query x y p)

end ProofCoding
