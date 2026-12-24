import ProofCoding.Beta
import Mathlib.Tactic.Common
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite Horn programs on natural numbers

A ground fact is one natural number. A rule has a head, a finite list of
premises and arithmetic side conditions. All occurrences of a variable in
one firing share a single substitution. Each premise of a trace must
occur on a strictly earlier line.
-/

namespace ProofCoding

def join (x y : ℕ) : ℕ := (x + y) * (x + y) + x + 1

inductive Expr where
  | var (i : ℕ)
  | lit (n : ℕ)
  | pair (x y : Expr)
  | add (x y : Expr)
  | mul (x y : Expr)
  deriving DecidableEq, Repr

namespace Expr

def eval (v : ℕ → ℕ) : Expr → ℕ
  | .var i => v i
  | .lit n => n
  | .pair x y => join (eval v x) (eval v y)
  | .add x y => eval v x + eval v y
  | .mul x y => eval v x * eval v y

def vars : Expr → List ℕ
  | .var i => [i]
  | .lit _ => []
  | .pair a b | .add a b | .mul a b => vars a ++ vars b

theorem eval_congr (e : Expr) {v w : ℕ → ℕ} (h : ∀ i ∈ e.vars, v i = w i) :
    eval v e = eval w e := by
  induction e with
  | var i => exact h i (by simp [vars])
  | lit _ => rfl
  | pair x y ix iy =>
    have hx := ix (fun i hi => h i (by simp only [vars,List.mem_append]; exact Or.inl hi))
    have hy := iy (fun i hi => h i (by simp only [vars,List.mem_append]; exact Or.inr hi))
    simp only [eval,hx,hy]
  | add x y ix iy =>
    have hx := ix (fun i hi => h i (by simp only [vars,List.mem_append]; exact Or.inl hi))
    have hy := iy (fun i hi => h i (by simp only [vars,List.mem_append]; exact Or.inr hi))
    simp only [eval,hx,hy]
  | mul x y ix iy =>
    have hx := ix (fun i hi => h i (by simp only [vars,List.mem_append]; exact Or.inl hi))
    have hy := iy (fun i hi => h i (by simp only [vars,List.mem_append]; exact Or.inr hi))
    simp only [eval,hx,hy]

end Expr

structure Rule where
  head : Expr
  body : List Expr
  tests : List (Expr × Expr)
  deriving DecidableEq, Repr

def Rule.vars (r : Rule) : List ℕ :=
  r.head.vars ++ (r.body.flatMap Expr.vars ++
    r.tests.flatMap (fun t => t.1.vars ++ t.2.vars))

def Rule.Fires (r : Rule) (v : ℕ → ℕ) (x : ℕ) (P : ℕ → Prop) : Prop :=
  Expr.eval v r.head = x ∧
  (∀ t ∈ r.tests, Expr.eval v t.1 < Expr.eval v t.2) ∧
  (∀ e ∈ r.body, P (Expr.eval v e))

theorem Rule.fires_congr (r : Rule) {v w : ℕ → ℕ}
    (h : ∀ i ∈ r.vars, v i = w i) (x : ℕ) (P : ℕ → Prop) :
    r.Fires v x P ↔ r.Fires w x P := by
  have hh := r.head.eval_congr (v := v) (w := w)
    (fun i hi => h i (List.mem_append.mpr (.inl hi)))
  unfold Rule.Fires
  rw [hh]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    have m (i : ℕ) (hi : i ∈ t.1.vars ++ t.2.vars) : v i = w i :=
      h i (List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨t,ht,hi⟩)))))
    rw [t.1.eval_congr (w := w) (fun i hi => m i (List.mem_append.mpr (.inl hi))),
        t.2.eval_congr (w := w) (fun i hi => m i (List.mem_append.mpr (.inr hi)))]
  · apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    rw [e.eval_congr (w := w) (fun i hi => h i (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨e,he,hi⟩))))))]

inductive Derives (rules : List Rule) : ℕ → Prop where
  | step (r : Rule) (hr : r ∈ rules) (v : ℕ → ℕ)
      (tests : ∀ t ∈ r.tests, Expr.eval v t.1 < Expr.eval v t.2)
      (prev : ∀ e ∈ r.body, Derives rules (Expr.eval v e)) :
      Derives rules (Expr.eval v r.head)

def inputs (x y : ℕ) : ℕ → ℕ
  | 0 => x
  | 1 => y
  | _ => 0

def FiresAt (rules : List Rule) (x : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ r ∈ rules, ∃ v, r.Fires v x P

def BoundedStep (rules : List Rule) (p x : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ r ∈ rules, ∃ v : ℕ → ℕ, (∀ i ∈ r.vars, v i ≤ p) ∧ r.Fires v x P

def Certificate (rules : List Rule) (goal p : ℕ) : Prop :=
  ∃ a ≤ p, ∃ b ≤ p, ∃ n ≤ p, beta a b n = goal ∧
    ∀ i ≤ n, BoundedStep rules p (beta a b i)
      (fun e => ∃ j, j < i ∧ beta a b j = e)

namespace Horn
variable {rules : List Rule} {x y : ℕ} {P Q : ℕ → Prop}

theorem mono (h : FiresAt rules x P) (pq : ∀ z, P z → Q z) :
    FiresAt rules x Q := by
  obtain ⟨r,hr,v,hx,ht,hb⟩ := h
  exact ⟨r,hr,v,hx,ht,fun e he => pq _ (hb e he)⟩

def Earlier (xs : List ℕ) (i z : ℕ) : Prop := ∃ j, j < i ∧ xs[j]? = some z

def Valid (rules : List Rule) (xs : List ℕ) : Prop :=
  ∀ i z, xs[i]? = some z → FiresAt rules z (Earlier xs i)

theorem empty : Valid rules [] := by
  intro i z h
  simp at h

theorem append {xs ys : List ℕ} (hx : Valid rules xs) (hy : Valid rules ys) :
    Valid rules (xs ++ ys) := by
  intro i z h
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    apply mono (hx i z h)
    rintro w ⟨j,hj,e⟩
    exact ⟨j,hj,by rw [List.getElem?_append_left (hj.trans hi),e]⟩
  · have hi' : xs.length ≤ i := le_of_not_gt hi
    rw [List.getElem?_append_right hi'] at h
    apply mono (hy _ z h)
    rintro w ⟨j,hj,e⟩
    refine ⟨xs.length + j,by omega,?_⟩
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,e]

theorem snoc {xs : List ℕ} (hx : Valid rules xs)
    (step : FiresAt rules x (fun z => z ∈ xs)) : Valid rules (xs ++ [x]) := by
  intro i z h
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at h
    apply mono (hx i z h)
    rintro w ⟨j,hj,e⟩
    exact ⟨j,hj,by rw [List.getElem?_append_left (hj.trans hi),e]⟩
  · have hi' : xs.length ≤ i := le_of_not_gt hi
    rw [List.getElem?_append_right hi'] at h
    obtain ⟨hl,hz⟩ := List.getElem?_eq_some_iff.mp h
    have len : i - xs.length = 0 := by simp only [List.length_cons,List.length_nil] at hl; omega
    rw [len] at h
    have ex : x = z := Option.some.inj h
    rw [← ex]
    refine mono step ?_
    intro w hw
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hw
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hj
    exact ⟨j,lt.trans_le hi',by rw [List.getElem?_append_left lt,hj]⟩

theorem combine (v : ℕ → ℕ) (es : List Expr)
    (h : ∀ e ∈ es, ∃ xs : List ℕ, Valid rules xs ∧ Expr.eval v e ∈ xs) :
    ∃ xs : List ℕ, Valid rules xs ∧ ∀ e ∈ es, Expr.eval v e ∈ xs := by
  induction es with
  | nil => exact ⟨[],empty,by simp⟩
  | cons e es ih =>
    obtain ⟨xs,hx,mem⟩ := h e List.mem_cons_self
    obtain ⟨ys,hy,allMem⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    refine ⟨xs ++ ys,append hx hy,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact List.mem_append.mpr (.inl mem)
    · exact List.mem_append.mpr (.inr (allMem u hu'))

theorem trace (h : Derives rules x) : ∃ xs : List ℕ, Valid rules xs ∧ x ∈ xs := by
  induction h with
  | step r hr v tests prev ih =>
    obtain ⟨xs,hx,mem⟩ := combine v r.body ih
    have step : FiresAt rules (Expr.eval v r.head) (fun z => z ∈ xs) :=
      ⟨r,hr,v,rfl,tests,mem⟩
    exact ⟨_,snoc hx step,List.mem_append.mpr (.inr (by simp))⟩

theorem cert_of_trace {xs : List ℕ} (h : Valid rules xs) (mem : x ∈ xs) :
    ∃ p, Certificate rules x p := by
  classical
  obtain ⟨n,hn,ex⟩ := List.mem_iff_getElem.mp mem
  let a := (tableCode xs).1
  let b := (tableCode xs).2
  have steps (i : Fin (n+1)) : ∃ r ∈ rules, ∃ v, r.Fires v (beta a b i.val)
      (fun e => ∃ j, j < i.val ∧ beta a b j = e) := by
    have hi : i.val < xs.length := by omega
    have e : beta a b i.val = xs[i.val] := beta_table xs i.val hi
    rw [e]
    apply mono (h i.val xs[i.val] (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩))
    rintro z ⟨j,hj,hz⟩
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hz
    exact ⟨j,hj,(beta_table xs j lt).trans eq⟩
  choose r hr v hv using steps
  let cost (i : Fin (n+1)) : ℕ := (r i).vars.toFinset.sup (v i)
  let cap := Finset.univ.sup cost
  let p := max a (max b (max n cap))
  have hp : cap ≤ p := by unfold p; omega
  refine ⟨p,a,by unfold p; omega,b,by unfold p; omega,n,by unfold p; omega,
    (beta_table xs n hn).trans ex,?_⟩
  intro i hi
  let k : Fin (n+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  refine ⟨r k,hr k,v k,?_,hv k⟩
  intro j hj
  have cost_le : cost k ≤ cap := Finset.le_sup (f := cost) (Finset.mem_univ k)
  have vc : v k j ≤ cost k :=
    Finset.le_sup (f := v k) (List.mem_toFinset.mpr hj)
  exact vc.trans (cost_le.trans hp)

theorem cert_sound {p : ℕ} (h : Certificate rules x p) : Derives rules x := by
  obtain ⟨a,_,b,_,n,_,e,hs⟩ := h
  have line (i : ℕ) (hi : i ≤ n) : Derives rules (beta a b i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨r,hr,v,_,hv,tests,body⟩ := hs i hi
      rw [← hv]
      apply Derives.step r hr v tests
      intro u hu
      obtain ⟨j,hj,eq⟩ := body u hu
      rw [← eq]
      exact ih j hj (hj.le.trans hi)
  exact e ▸ line n le_rfl

end Horn

theorem certificate_iff (rules : List Rule) (goal : ℕ) :
    (∃ p, Certificate rules goal p) ↔ Derives rules goal := by
  constructor
  · rintro ⟨p,hp⟩
    exact Horn.cert_sound hp
  · intro h
    obtain ⟨xs,hx,hg⟩ := Horn.trace h
    exact Horn.cert_of_trace hx hg

end ProofCoding
