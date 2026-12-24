import ProofCoding.Internal

/-!
# What a finite Horn certificate says in a Boffa–Mac Lane model

The line index, codes, and rule substitutions range over the model's
numbers. The program and its lists of premises are standard finite syntax.
Each reference to a line is a remainder relation. No internal quotient or
remainder function is chosen. Soundness uses a least bad line for a
predicate represented by a set of the model.
-/

noncomputable section

namespace ProofCoding.Internal
open FirstOrder Language StrictHomogeneity StrictHomogeneity.BoundedBoffa
open BoffaF.Obstruction

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

variable (D : BM)

def args (x y : NatIn D) : ℕ → NatIn D
  | 0 => x
  | 1 => y
  | _ => PA.numeral D 0

def registers (v : ℕ → NatIn D) (i : ℕ) := v (8+i)

theorem subst_eval (s : ℕ → Expr) (v : ℕ → NatIn D) (e : Expr) :
    expr D v (Horn.substitute s e) = expr D (fun j => expr D v (s j)) e := by
  induction e <;> simp only [Horn.substitute,expr, *]

theorem local_eval (v : ℕ → NatIn D) (e : Expr) :
    expr D v (Horn.localTerm e) = expr D (registers D v) e :=
  subst_eval D _ v e

theorem registers_update (v : ℕ → NatIn D) (x : NatIn D) :
    registers D (Function.update v 7 x) = registers D v := by
  funext j
  exact Function.update_of_ne (by omega : 8+j ≠ 7) _ _

theorem query_eval (v : ℕ → NatIn D) (e : Expr) :
    expr D v (Horn.queryTerm e) = expr D (args D (v 0) (v 1)) e := by
  rw [Horn.queryTerm,subst_eval]
  congr 1
  funext j
  match j with
  | 0 => rfl
  | 1 => rfl
  | k+2 => simp [args,expr]

theorem expr_congr (e : Expr) {v w : ℕ → NatIn D} (h : ∀ k ∈ e.vars, v k = w k) :
    expr D v e = expr D w e := by
  induction e with
  | var j => exact h j (by simp [Expr.vars])
  | lit => rfl
  | pair x y ix iy =>
    have hx := ix (fun i hi => h i (by simp only [Expr.vars,List.mem_append]; exact Or.inl hi))
    have hy := iy (fun i hi => h i (by simp only [Expr.vars,List.mem_append]; exact Or.inr hi))
    simp only [expr,hx,hy]
  | add x y ix iy =>
    have hx := ix (fun i hi => h i (by simp only [Expr.vars,List.mem_append]; exact Or.inl hi))
    have hy := iy (fun i hi => h i (by simp only [Expr.vars,List.mem_append]; exact Or.inr hi))
    simp only [expr,hx,hy]
  | mul x y ix iy =>
    have hx := ix (fun i hi => h i (by simp only [Expr.vars,List.mem_append]; exact Or.inl hi))
    have hy := iy (fun i hi => h i (by simp only [Expr.vars,List.mem_append]; exact Or.inr hi))
    simp only [expr,hx,hy]

theorem eval_every {α : Type} (f : α → Code) (xs : List α) (v : ℕ → NatIn D) :
    eval D v (Horn.every f xs) ↔ ∀ x ∈ xs, eval D v (f x) := by
  induction xs with
  | nil => simp [Horn.every,eval_neg,eval]
  | cons x xs ih =>
    rw [Horn.every,eval_conj,ih]
    constructor
    · rintro ⟨h,t⟩ u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact h
      · exact t u hu
    · exact fun h => ⟨h _ List.mem_cons_self,fun u hu => h u (List.mem_cons_of_mem _ hu)⟩

theorem eval_some (f : Rule → Code) (rs : List Rule) (v : ℕ → NatIn D) :
    eval D v (Horn.someRule f rs) ↔ ∃ r ∈ rs, eval D v (f r) := by
  induction rs with
  | nil => simp [Horn.someRule,eval]
  | cons r rs ih =>
    rw [Horn.someRule,eval_disj,ih]
    constructor
    · rintro (h | ⟨u,hu,h⟩)
      · exact ⟨r,List.mem_cons_self,h⟩
      · exact ⟨u,List.mem_cons_of_mem _ hu,h⟩
    · rintro ⟨u,hu,h⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact Or.inl h
      · exact Or.inr ⟨u,hu,h⟩

theorem previous_iff (v : ℕ → NatIn D) (e : Expr) :
    eval D v (Horn.previous e) ↔
      ∃ j, j < v 6 ∧ beta D (v 3) (v 4) j (expr D (registers D v) e) := by
  rw [Horn.previous,eval_ex]
  apply exists_congr
  intro j
  simp only [eval_conj,eval,expr,local_eval,registers_update,
    Function.update_self,Function.update_of_ne (by decide : (6 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (3 : ℕ) ≠ 7),
    Function.update_of_ne (by decide : (4 : ℕ) ≠ 7)]
  exact ⟨fun h => h.2,fun h => ⟨h.1.le,h⟩⟩

def Fires (r : Rule) (w : ℕ → NatIn D) (a b i : NatIn D) : Prop :=
  beta D a b i (expr D w r.head) ∧
  (∀ t ∈ r.tests, expr D w t.1 < expr D w t.2) ∧
  (∀ e ∈ r.body, ∃ j, j < i ∧ beta D a b j (expr D w e))

theorem fires_congr (r : Rule) {v w : ℕ → NatIn D} (h : ∀ k ∈ r.vars, v k = w k)
    (a b i : NatIn D) : Fires D r v a b i ↔ Fires D r w a b i := by
  have hh := expr_congr D r.head (v := v) (w := w)
    (fun k hk => h k (List.mem_append.mpr (.inl hk)))
  unfold Fires
  rw [hh]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    have m (j : ℕ) (hj : j ∈ t.1.vars ++ t.2.vars) : v j = w j :=
      h j (List.mem_append.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨t,ht,hj⟩)))))
    rw [expr_congr D t.1 (v := v) (w := w) (fun k hk => m k (List.mem_append.mpr (.inl hk))),
        expr_congr D t.2 (v := v) (w := w) (fun k hk => m k (List.mem_append.mpr (.inr hk)))]
  · apply forall_congr'
    intro e
    apply forall_congr'
    intro he
    rw [expr_congr D e (v := v) (w := w) (fun k hk => h k (List.mem_append.mpr
      (.inr (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨e,he,hk⟩))))))]

theorem applyRule_iff (v : ℕ → NatIn D) (r : Rule) :
    eval D v (Horn.applyRule r) ↔ Fires D r (registers D v) (v 3) (v 4) (v 6) := by
  simp only [Horn.applyRule,eval_conj,eval_every,previous_iff,eval,expr,local_eval,Fires]

theorem allocate_iff (is : List ℕ) (c : Code) (v : ℕ → NatIn D) :
    eval D v (Horn.allocate is c) ↔ ∃ u : ℕ → NatIn D,
      (∀ k, k < 8 → u k = v k) ∧
      (∀ k ∈ is, u (8+k) ≤ v 2) ∧
      (∀ k ∉ is, u (8+k) = v (8+k)) ∧ eval D u c := by
  induction is generalizing v with
  | nil =>
    rw [Horn.allocate]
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
    rw [Horn.allocate, eval_ex, expr]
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

theorem firing_iff (v : ℕ → NatIn D) (r : Rule) :
    eval D v (Horn.firing r) ↔ ∃ w : ℕ → NatIn D, (∀ k ∈ r.vars, w k ≤ v 2) ∧
      Fires D r w (v 3) (v 4) (v 6) := by
  rw [Horn.firing,allocate_iff]
  have fires (u : ℕ → NatIn D) (low : ∀ k, k < 8 → u k = v k) :
      eval D u (Horn.applyRule r) ↔
        Fires D r (registers D u) (v 3) (v 4) (v 6) := by
    rw [applyRule_iff,low 3 (by decide),low 4 (by decide),low 6 (by decide)]
  constructor
  · rintro ⟨u,low,bs,_,h⟩
    exact ⟨registers D u,bs,(fires u low).mp h⟩
  · rintro ⟨w,bs,h⟩
    let u : ℕ → NatIn D := fun k => if k-8 ∈ r.vars ∧ 8 ≤ k then w (k-8) else v k
    have low (k : ℕ) (lt : k < 8) : u k = v k := by simp [u,not_le.mpr lt]
    have same (k : ℕ) (hk : k ∈ r.vars) : registers D u k = w k := by
      simp [registers,u,hk]
    refine ⟨u,low,fun k hk => (same k hk).trans_le (bs k hk),?_,(fires u low).mpr ?_⟩
    · intro k hk
      simp [u,hk]
    · exact (fires_congr D r same _ _ _).mpr h

def Step (rules : List Rule) (p a b i : NatIn D) : Prop :=
  ∃ r ∈ rules, ∃ w : ℕ → NatIn D, (∀ k ∈ r.vars, w k ≤ p) ∧ Fires D r w a b i

theorem step_iff (rules : List Rule) (v : ℕ → NatIn D) :
    eval D v (Horn.stepCode rules) ↔ Step D rules (v 2) (v 3) (v 4) (v 6) := by
  rw [Horn.stepCode,eval_some]
  apply exists_congr
  intro r
  exact and_congr Iff.rfl (firing_iff D v r)

def Certificate (rules : List Rule) (goal p : NatIn D) : Prop :=
  ∃ a ≤ p, ∃ b ≤ p, ∃ n ≤ p, beta D a b n goal ∧
    ∀ i ≤ n, Step D rules p a b i

theorem program_iff (rules : List Rule) (query : Expr) (v : ℕ → NatIn D) :
    eval D v (Horn.program rules query) ↔
      Certificate D rules (expr D (args D (v 0) (v 1)) query) (v 2) := by
  simp [Horn.program,eval_ex,eval_conj,eval,expr,query_eval,step_iff,
    Certificate,Function.update_apply]

theorem check_cert (rules : List Rule) (goal : ℕ) (p : NatIn D) :
    PA.predHolds D (ProofCoding.check rules goal) p ↔
      Certificate D rules (PA.numeral D goal) p := by
  rw [check_iff,program_iff] <;> rfl

theorem checker_cert (rules : List Rule) (query : Expr) (x y p : NatIn D) :
    (ProofCoding.checker rules query).Realize ![x,y,p] ↔
      Certificate D rules (expr D (args D x y) query) p := by
  rw [checker_iff,program_iff] <;> rfl

/-- Fixing the two parameters leaves a bounded-definable graph on the
internal omega. This does not presume that every row is inhabited. -/
theorem beta_bounded (a b : NatIn D) :
    ∃ R : D → D → Prop, BDefRel (MemB D) R ∧
      ∀ i y : NatIn D, R i.val y.val ↔ beta D a b i y := by
  let A : Build.T (Fin 2) 2 := .var (.inl 0)
  let B : Build.T (Fin 2) 2 := .var (.inl 1)
  let I : Build.T (Fin 2) 2 := .var (.inr 0)
  let Y : Build.T (Fin 2) 2 := .var (.inr 1)
  obtain ⟨R,hd,he⟩ := PA.arithmetic_bounded ![a,b] (Build.row A B I Y)
  refine ⟨fun x y => R ![x,y],?_,?_⟩
  · unfold BDefRel
    apply bdef_congr hd
    intro w
    have e : w = ![w 0,w 1] := by funext j; fin_cases j <;> rfl
    exact iff_of_eq (congrArg R e)
  · intro i y
    have e : Subtype.val ∘ ![i,y] = ![i.val,y.val] := by
      funext j
      fin_cases j <;> rfl
    exact (iff_of_eq (congrArg R e.symm)).trans
      ((he ![i,y]).trans (row_iff D A B I Y ![a,b] ![i,y]))

/-- A cap restricts data and rule variables. The representation of the
sequence and its length may themselves be larger than this cap. -/
def Capped (rules : List Rule) (goal t : NatIn D) : Prop :=
  ∃ a b n, beta D a b n goal ∧
    ∀ i ≤ n, Step D rules t a b i ∧ ∃ y ≤ t, beta D a b i y

theorem capped_of_cert {rules : List Rule} {goal p : NatIn D}
    (h : Certificate D rules goal p) : Capped D rules goal p := by
  obtain ⟨a,ha,b,_,n,_,last,steps⟩ := h
  refine ⟨a,b,n,last,?_⟩
  intro i hi
  refine ⟨steps i hi,?_⟩
  obtain ⟨r,_,w,_,head,_,_⟩ := steps i hi
  exact ⟨expr D w r.head,(beta_bound D head).trans ha,head⟩

theorem step_mono {rules : List Rule} {p t a b i : NatIn D}
    (h : Step D rules p a b i) (le : p ≤ t) : Step D rules t a b i := by
  obtain ⟨r,hr,w,bounds,fires⟩ := h
  exact ⟨r,hr,w,fun j hj => (bounds j hj).trans le,fires⟩

theorem capped_mono {rules : List Rule} {goal t u : NatIn D}
    (h : Capped D rules goal t) (le : t ≤ u) : Capped D rules goal u := by
  obtain ⟨a,b,n,last,steps⟩ := h
  refine ⟨a,b,n,last,?_⟩
  intro i hi
  obtain ⟨step,y,hy,row⟩ := steps i hi
  exact ⟨step_mono D step le,y,hy.trans le,row⟩

/-- To return to the compiled proof checker it suffices to increase
the proof bound. This keeps all three sequence parameters unchanged. -/
theorem cert_of_capped {rules : List Rule} {goal t : NatIn D}
    (h : Capped D rules goal t) : ∃ p, Certificate D rules goal p := by
  obtain ⟨a,b,n,last,steps⟩ := h
  let p := max (max a b) (max n t)
  have hab : max a b ≤ p := le_max_left _ _
  have hnt : max n t ≤ p := le_max_right _ _
  refine ⟨p,a,(le_max_left _ _).trans hab,b,(le_max_right _ _).trans hab,
    n,(le_max_left _ _).trans hnt,last,?_⟩
  intro i hi
  exact step_mono D (steps i hi).1 ((le_max_right _ _).trans hnt)

theorem capped_iff {rules : List Rule} {goal : NatIn D} :
    (∃ t, Capped D rules goal t) ↔ ∃ p, Certificate D rules goal p :=
  ⟨fun ⟨_,h⟩ => cert_of_capped D h,fun ⟨p,h⟩ => ⟨p,capped_of_cert D h⟩⟩

theorem capped_bound {rules : List Rule} {goal t : NatIn D}
    (h : Capped D rules goal t) : goal ≤ t := by
  obtain ⟨a,b,n,last,steps⟩ := h
  obtain ⟨y,hy,row⟩ := (steps n le_rfl).2
  rw [beta_unique D last row]
  exact hy

theorem cert_bound {rules : List Rule} {goal p : NatIn D}
    (h : Certificate D rules goal p) : goal ≤ p :=
  capped_bound D (capped_of_cert D h)

/-- The conclusion of an accepted certificate belongs to every
internally represented collection closed under the program. The minimum
principle is applied to a bounded formula in the language of sets. -/
theorem cert_sound_capped {rules : List Rule} {goal t : NatIn D}
    (h : Capped D rules goal t) (P : NatIn D → Prop)
    (stored : ∃ S : D, ∀ i : NatIn D, i ≤ t → (MemB D i.val S ↔ P i))
    (closed : ∀ r ∈ rules, ∀ w : ℕ → NatIn D,
      (∀ k ∈ r.vars, w k ≤ t) →
      (∀ t ∈ r.tests, expr D w t.1 < expr D w t.2) →
      expr D w r.head ≤ t →
      (∀ e ∈ r.body, expr D w e ≤ t ∧ P (expr D w e)) → P (expr D w r.head)) :
    P goal := by
  obtain ⟨a,b,n,last,steps⟩ := h
  have small {i y : NatIn D} (hi : i ≤ n) (hy : beta D a b i y) : y ≤ t := by
    obtain ⟨z,hz,hz'⟩ := (steps i hi).2
    rw [beta_unique D hy hz']
    exact hz
  obtain ⟨S,hs⟩ := stored
  obtain ⟨R,hd,hr⟩ := beta_bounded D a b
  let bad : D → Prop := fun x =>
    ∃ y, MemB D y (NatIn.omegaSet D) ∧ R x y ∧ ¬ MemB D y S
  have bd : BDef (MemB D) (fun w : Fin 1 → D => bad (w 0)) := by
    apply bdef_congr (bdef_ex (.constant (NatIn.omegaSet D))
      (bdef_and (bdef_rel_apply hd (.var 0) (.var 1))
        (bdef_not (bdef_mem (.var 1) (.constant S)))))
    intro w
    rfl
  by_contra no
  have failure : bad n.val :=
    ⟨goal.val,NatIn.mem goal,(hr n goal).mpr last,fun hm => no ((hs _ (small le_rfl last)).mp hm)⟩
  obtain ⟨i,⟨y,hy,entry,miss⟩,least⟩ := NatIn.minimum bad bd ⟨n,failure⟩
  let z : NatIn D := ⟨y,(NatIn.mem_omega y).mp hy⟩
  have hi : i ≤ n := least n failure
  obtain ⟨r,mem,w,bounds,head,tests,body⟩ := (steps i hi).1
  have eq : expr D w r.head = z := beta_unique D head ((hr i z).mp entry)
  apply miss
  apply (hs z (small hi ((hr i z).mp entry))).mpr
  rw [← eq]
  apply closed r mem w bounds tests (small hi head)
  intro e he
  obtain ⟨j,hj,earlier⟩ := body e he
  refine ⟨small (hj.le.trans hi) earlier,(hs _ (small (hj.le.trans hi) earlier)).mp ?_⟩
  by_contra hx
  exact not_le_of_gt hj (least j ⟨_,NatIn.mem (expr D w e),(hr j (expr D w e)).mpr earlier,hx⟩)

theorem cert_sound_bounded {rules : List Rule} {goal p : NatIn D}
    (h : Certificate D rules goal p) (P : NatIn D → Prop)
    (stored : ∃ S : D, ∀ i : NatIn D, i ≤ p → (MemB D i.val S ↔ P i))
    (closed : ∀ r ∈ rules, ∀ w : ℕ → NatIn D,
      (∀ k ∈ r.vars, w k ≤ p) →
      (∀ t ∈ r.tests, expr D w t.1 < expr D w t.2) →
      expr D w r.head ≤ p →
      (∀ e ∈ r.body, expr D w e ≤ p ∧ P (expr D w e)) → P (expr D w r.head)) :
    P goal :=
  cert_sound_capped D (capped_of_cert D h) P stored closed

theorem cert_sound {rules : List Rule} {goal p : NatIn D}
    (h : Certificate D rules goal p) (P : NatIn D → Prop)
    (stored : ∃ S : D, ∀ i : NatIn D, MemB D i.val S ↔ P i)
    (closed : ∀ r ∈ rules, ∀ w : ℕ → NatIn D,
      (∀ t ∈ r.tests, expr D w t.1 < expr D w t.2) →
      (∀ e ∈ r.body, P (expr D w e)) → P (expr D w r.head)) :
    P goal := by
  obtain ⟨S,hs⟩ := stored
  refine cert_sound_bounded D h P ⟨S,fun i _ => hs i⟩ ?_
  intro r hr w _ tests _ prev
  exact closed r hr w tests (fun e he => (prev e he).2)

/-- An arithmetic formula with arbitrary fixed parameters gives one
admissible invariant for all internally many steps. -/
theorem cert_sound_formula {rules : List Rule} {goal p : NatIn D}
    (h : Certificate D rules goal p) {α : Type} (v : α → NatIn D)
    (φ : PA.lang.BoundedFormula α 1)
    (closed : ∀ r ∈ rules, ∀ w : ℕ → NatIn D,
      (∀ t ∈ r.tests, expr D w t.1 < expr D w t.2) →
      (∀ e ∈ r.body, φ.Realize v ![expr D w e]) → φ.Realize v ![expr D w r.head]) :
    φ.Realize v ![goal] :=
  cert_sound D h (fun i => φ.Realize v ![i]) (PA.unary_exists v φ) closed

end ProofCoding.Internal
end
