import ProofCoding.Injective

/-!
# Semantic invariant for the arithmetic ground calculus

The interpretation is total on numbers. It agrees with the intended
semantics on all the displayed constructors. Providing values on the
remaining inputs lets the soundness argument work even if some side
conditions checking well-formedness are discarded.

The environment passes an assignment of parameters to the assignment
of bound variables. The field j can be interpreted by the identity when
checking a proof in the pure language.
-/

namespace ProofCoding.Num
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

attribute [local irreducible] ProofCoding.join

structure Sem where
  D : Type
  d0 : D
  E : D → D → Prop
  j : D → D

namespace Sem
variable (s : Sem)

def tm (v : ℕ → s.D) (t : ℕ) : s.D :=
  match h : parse t with
  | (0,[i]) => v i
  | (1,[x]) => s.j (tm v x)
  | _ => s.d0
termination_by t
decreasing_by
  apply parse_smaller t
  rw [h]
  simp

@[simp] theorem tm_vr (v : ℕ → s.D) (i : ℕ) : s.tm v (vr i) = v i := by
  rw [tm]
  split <;> simp_all [vr]

@[simp] theorem tm_sh (v : ℕ → s.D) (x : ℕ) : s.tm v (sh x) = s.j (s.tm v x) := by
  rw [tm]
  split <;> simp_all [sh]

def fm (v : ℕ → s.D) (n p : ℕ) : Prop :=
  match h : parse p with
  | (2,[]) => False
  | (3,[x,y]) => s.tm v x = s.tm v y
  | (4,[x,y]) => s.E (s.tm v x) (s.tm v y)
  | (5,[x,y]) => fm v n x → fm v n y
  | (6,[x]) => ∀ y, fm (Function.update v n y) (n+1) x
  | _ => False
termination_by p
decreasing_by
  all_goals
    apply parse_smaller p
    rw [h]
    simp

@[simp] theorem fm_fals (v : ℕ → s.D) (n : ℕ) : s.fm v n fals ↔ False := by
  rw [fm]
  split <;> simp_all [fals]

@[simp] theorem fm_eqn (v : ℕ → s.D) (n x y : ℕ) :
    s.fm v n (eqn x y) ↔ s.tm v x = s.tm v y := by
  rw [fm]
  split <;> simp_all [eqn]

@[simp] theorem fm_mem (v : ℕ → s.D) (n x y : ℕ) :
    s.fm v n (mem x y) ↔ s.E (s.tm v x) (s.tm v y) := by
  rw [fm]
  split <;> simp_all [mem]

@[simp] theorem fm_imp (v : ℕ → s.D) (n p q : ℕ) :
    s.fm v n (imp p q) ↔ (s.fm v n p → s.fm v n q) := by
  rw [fm]
  split <;> simp_all [imp]

@[simp] theorem fm_allF (v : ℕ → s.D) (n p : ℕ) :
    s.fm v n (allF p) ↔ ∀ x, s.fm (Function.update v n x) (n+1) p := by
  rw [fm]
  split <;> simp_all [allF]

def TrueAt (p : ℕ) : Prop := s.fm (fun _ => s.d0) 0 p

def assignment (v : ℕ → s.D) : ℕ → ℕ → ℕ → s.D
  | 0,_ => fun _ => s.d0
  | n+1,w =>
      if w = 0 then fun _ => s.d0 else
        Function.update (assignment v n (splitPair w).2) n (s.tm v (splitPair w).1)

@[simp] theorem assignment_empty (v : ℕ → s.D) (n : ℕ) :
    s.assignment v n 0 = fun _ => s.d0 := by
  cases n <;> simp [assignment]

@[simp] theorem assignment_join (v : ℕ → s.D) (n x w : ℕ) :
    s.assignment v (n+1) (join x w) =
      Function.update (s.assignment v n w) n (s.tm v x) := by
  simp [assignment]

def sat (v : ℕ → s.D) (a : ℕ) : Prop :=
  match parse a with
  | (7,[x,y]) => s.tm v x = s.tm v y
  | (8,[x,y]) => s.E (s.tm v x) (s.tm v y)
  | (9,[n,p,w]) => s.fm (s.assignment v n w) n p
  | _ => False

@[simp] theorem sat_eqG (v : ℕ → s.D) (x y : ℕ) :
    s.sat v (eqG x y) ↔ s.tm v x = s.tm v y := by simp [sat,eqG]

@[simp] theorem sat_memG (v : ℕ → s.D) (x y : ℕ) :
    s.sat v (memG x y) ↔ s.E (s.tm v x) (s.tm v y) := by simp [sat,memG]

@[simp] theorem sat_holds (v : ℕ → s.D) (n p w : ℕ) :
    s.sat v (holds n p w) ↔ s.fm (s.assignment v n w) n p := by simp [sat,holds]

@[simp] theorem sat_entry (v : ℕ → s.D) (p : ℕ) :
    s.sat v (entry p) ↔ s.TrueAt p := by simp [entry,TrueAt]

def Literal (v : ℕ → s.D) (b a : ℕ) : Prop :=
  (b = 1 → s.sat v a) ∧ (b = 0 → ¬ s.sat v a)

private theorem tail_lt (g : ℕ) (h : g ≠ 0) : (splitPair g).2 < g := by
  classical
  unfold splitPair
  split
  · rename_i hp
    exact (right_lt_join hp.choose.1 hp.choose.2).trans_eq hp.choose_spec
  · exact Nat.pos_of_ne_zero h

def Fits (v : ℕ → s.D) (g : ℕ) : Prop :=
  if h : g = 0 then True else
    s.Literal v (splitPair (splitPair g).1).1 (splitPair (splitPair g).1).2 ∧
    Fits v (splitPair g).2
termination_by g
decreasing_by exact tail_lt g h

@[simp] theorem fits_zero (v : ℕ → s.D) : s.Fits v 0 := by
  rw [Fits]
  simp

theorem fits_join (v : ℕ → s.D) (x g : ℕ) :
    s.Fits v (join x g) ↔
      s.Literal v (splitPair x).1 (splitPair x).2 ∧ s.Fits v g := by
  rw [Fits]
  simp

@[simp] theorem fits_push (v : ℕ → s.D) (b a g : ℕ) :
    s.Fits v (push b a g) ↔ s.Literal v b a ∧ s.Fits v g := by
  simp [push,signed,fits_join]


def Closed (extra : ℕ → Prop) (d g : ℕ) : Prop := extra d → ∀ v, ¬ s.Fits v g

theorem closed_zero {extra : ℕ → Prop} {d : ℕ} (h : s.Closed extra d 0) :
    ¬ extra d := fun hd => h hd (fun _ => s.d0) (s.fits_zero _)

def Lookup (n w i x : ℕ) : Prop :=
  ∀ v, s.assignment v n w i = s.tm v x

def Plug (n w x y : ℕ) : Prop :=
  ∀ v, s.tm (s.assignment v n w) x = s.tm v y

def FreshT (i t : ℕ) : Prop :=
  ∀ v y, s.tm (Function.update v i y) t = s.tm v t

def FreshE (i w : ℕ) : Prop :=
  ∀ v y n, s.assignment (Function.update v i y) n w = s.assignment v n w

def FreshN (i a : ℕ) : Prop :=
  (∀ v y, s.sat (Function.update v i y) a ↔ s.sat v a) ∧
    ∀ n p w, a = holds n p w → s.FreshE i w

/-- A negative universal needs the whole assignment of its body to be
unchanged when a fresh parameter is assigned its witnessing value. -/
def Safe (i g : ℕ) : Prop :=
  if h : g = 0 then True else
    s.FreshN i (splitPair (splitPair g).1).2 ∧ Safe i (splitPair g).2
termination_by g
decreasing_by exact tail_lt g h

@[simp] theorem safe_zero (i : ℕ) : s.Safe i 0 := by
  rw [Safe]
  simp

theorem safe_join (i x g : ℕ) : s.Safe i (join x g) ↔
    s.FreshN i (splitPair x).2 ∧ s.Safe i g := by
  rw [Safe]
  simp

theorem safe_push (i b a g : ℕ) : s.Safe i (push b a g) ↔
    s.FreshN i a ∧ s.Safe i g := by
  simp [push,signed,safe_join]

def FreshG (i g : ℕ) : Prop :=
  s.Safe i g ∧ ∀ v y, s.Fits v g → s.Fits (Function.update v i y) g

def Has (g b a : ℕ) : Prop :=
  (∀ v, s.Fits v g → s.Literal v b a) ∧ (∀ i, s.Safe i g → s.FreshN i a)

/-- Mere well-formedness side conditions are unnecessary for soundness
with the total evaluation above. They receive the trivial invariant. -/
def meaning (extra : ℕ → Prop) : ℕ → List ℕ → Prop
  | 14, [n,w,i,x] => s.Lookup n w i x
  | 15, [n,w,x,y] => s.Plug n w x y
  | 17, [i,t] => s.FreshT i t
  | 18, [i,w] => s.FreshE i w
  | 19, [i,a] => s.FreshN i a
  | 20, [i,g] => s.FreshG i g
  | 21, [g,b,a] => s.Has g b a
  | 22, [x] => s.TrueAt x
  | 23, [d,g] => s.Closed extra d g
  | _, _ => True

def fact (extra : ℕ → Prop) (H : ℕ → List ℕ → Prop) (z : ℕ) : Prop :=
  if 23 < (parse z).1 then H (parse z).1 (parse z).2
  else s.meaning extra (parse z).1 (parse z).2

variable (extra : ℕ → Prop) (H : ℕ → List ℕ → Prop)

theorem fact_low {i : ℕ} {xs : List ℕ} (hi : i ≤ 23) :
    s.fact extra H (tag i xs) ↔ s.meaning extra i xs := by
  simp [fact,not_lt.mpr hi]

theorem fact_other {i : ℕ} {xs : List ℕ} (hi : 23 < i) :
    s.fact extra H (tag i xs) ↔ H i xs := by
  simp [fact,hi]

attribute [local irreducible] fact

@[simp] theorem fact_ax (x : ℕ) :
    s.fact extra H (ax x) ↔ s.TrueAt x :=
  s.fact_low extra H (i := 22) (xs := [x]) (by decide)

@[simp] theorem fact_closes (d g : ℕ) :
    s.fact extra H (closes d g) ↔ s.Closed extra d g :=
  s.fact_low extra H (i := 23) (xs := [d,g]) (by decide)

@[simp] theorem fact_has (g b a : ℕ) :
    s.fact extra H (has g b a) ↔ s.Has g b a :=
  s.fact_low extra H (i := 21) (xs := [g,b,a]) (by decide)

theorem extra_close {H : ℕ → List ℕ → Prop} (d g : ℕ)
    (h : s.fact s.TrueAt H (has g 0 (entry d))) : s.Closed s.TrueAt d g := by
  intro hd v hv
  exact (((s.fact_has _ H _ _ _).mp h).1 v hv).2 rfl ((s.sat_entry v d).mpr hd)

end Sem
end
end ProofCoding.Num

namespace ProofCoding.Num.Sem
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
variable (s : Sem) (extra : ℕ → Prop) (H : ℕ → List ℕ → Prop)

private theorem add_fresh (i b a g : ℕ) (ha : s.FreshN i a) (hg : s.FreshG i g) :
    s.FreshG i (push b a g) := by
  refine ⟨(s.safe_push i b a g).mpr ⟨ha,hg.1⟩,?_⟩
  intro v y hv
  obtain ⟨lit,tail⟩ := (s.fits_push v b a g).mp hv
  refine (s.fits_push _ _ _ _).mpr ⟨?_,hg.2 v y tail⟩
  exact ⟨fun h => (ha.1 v y).mpr (lit.1 h),fun h e => lit.2 h ((ha.1 v y).mp e)⟩

private theorem pos {g x : ℕ} (h : s.Has g 1 x) {v : ℕ → s.D} (hv : s.Fits v g) :
    s.sat v x := (h.1 v hv).1 rfl

private theorem negH {g x : ℕ} (h : s.Has g 0 x) {v : ℕ → s.D} (hv : s.Fits v g) :
    ¬ s.sat v x := (h.1 v hv).2 rfl

private theorem witness (n w g d i p : ℕ)
    (h0 : s.Has g 0 (holds n (allF p) w)) (h1 : s.FreshG i g)
    (h2 : s.Closed extra d (push 0 (holds (n+1) p (join (vr i) w)) g)) :
    s.Closed extra d g := by
  classical
  intro hd v hv
  have no := s.negH h0 hv
  rw [s.sat_holds,s.fm_allF] at no
  obtain ⟨x,hx⟩ := not_forall.mp no
  have eq := (h0.2 i h1.1).2 n (allF p) w rfl v x n
  apply h2 hd (Function.update v i x)
  apply (s.fits_push _ _ _ _).mpr
  refine ⟨⟨fun h => (Nat.zero_ne_one h).elim,fun _ => ?_⟩,h1.2 v x hv⟩
  rw [s.sat_holds,s.assignment_join,eq,s.tm_vr,Function.update_self]
  exact hx

private def tracked (v : ℕ → ℕ) : List Expr → Prop
  | [] => True
  | e :: es => s.fact extra H (Expr.eval v e) ∧ tracked v es

private theorem track (v : ℕ → ℕ) (es : List Expr)
    (h : ∀ e ∈ es, s.fact extra H (Expr.eval v e)) : s.tracked extra H v es := by
  induction es with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem guards_of (v : ℕ → ℕ) (ts : List (Expr × Expr))
    (h : ∀ t ∈ ts, Expr.eval v t.1 < Expr.eval v t.2) : Guards v ts := by
  induction ts with
  | nil => trivial
  | cons x xs ih => exact ⟨h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/- Generated case support for the individual members of the finite Horn program. -/

private theorem fact_term (x : ℕ) :
    s.fact extra H (term x) ↔ True :=
  s.fact_low extra H (i := 10) (xs := [x]) (by decide)

private theorem fact_localTerm (n x : ℕ) :
    s.fact extra H (localTerm n x) ↔ True :=
  s.fact_low extra H (i := 11) (xs := [n,x]) (by decide)

private theorem fact_form (n x : ℕ) :
    s.fact extra H (form n x) ↔ True :=
  s.fact_low extra H (i := 12) (xs := [n,x]) (by decide)

private theorem fact_env (n w : ℕ) :
    s.fact extra H (env n w) ↔ True :=
  s.fact_low extra H (i := 13) (xs := [n,w]) (by decide)

private theorem fact_lookup (n w i x : ℕ) :
    s.fact extra H (lookup n w i x) ↔ s.Lookup n w i x :=
  s.fact_low extra H (i := 14) (xs := [n,w,i,x]) (by decide)

private theorem fact_plug (n w x y : ℕ) :
    s.fact extra H (plug n w x y) ↔ s.Plug n w x y :=
  s.fact_low extra H (i := 15) (xs := [n,w,x,y]) (by decide)

private theorem fact_node (a : ℕ) :
    s.fact extra H (node a) ↔ True :=
  s.fact_low extra H (i := 16) (xs := [a]) (by decide)

private theorem fact_freshT (i x : ℕ) :
    s.fact extra H (freshT i x) ↔ s.FreshT i x :=
  s.fact_low extra H (i := 17) (xs := [i,x]) (by decide)

private theorem fact_freshE (i w : ℕ) :
    s.fact extra H (freshE i w) ↔ s.FreshE i w :=
  s.fact_low extra H (i := 18) (xs := [i,w]) (by decide)

private theorem fact_freshN (i a : ℕ) :
    s.fact extra H (freshN i a) ↔ s.FreshN i a :=
  s.fact_low extra H (i := 19) (xs := [i,a]) (by decide)

private theorem fact_freshG (i g : ℕ) :
    s.fact extra H (freshG i g) ↔ s.FreshG i g :=
  s.fact_low extra H (i := 20) (xs := [i,g]) (by decide)

private theorem syntax_sound (r : Rule) (hr : r ∈ Program.syntaxRules)
    (v : ℕ → ℕ) (conds : Guards v r.tests) (body : s.tracked extra H v r.body) :
    s.fact extra H (Expr.eval v r.head) := by
  classical
  simp only [Program.syntaxRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply (s.fact_term extra H (vr (v 2))).mpr
    trivial
  · apply (s.fact_term extra H (sh (v 3))).mpr
    trivial
  · apply (s.fact_localTerm extra H (v 0) (vr (v 2))).mpr
    trivial
  · apply (s.fact_localTerm extra H (v 0) (sh (v 3))).mpr
    trivial
  · apply (s.fact_form extra H (v 0) fals).mpr
    trivial
  · apply (s.fact_form extra H (v 0) (eqn (v 3) (v 4))).mpr
    trivial
  · apply (s.fact_form extra H (v 0) (mem (v 3) (v 4))).mpr
    trivial
  · apply (s.fact_form extra H (v 0) (imp (v 3) (v 4))).mpr
    trivial
  · apply (s.fact_form extra H (v 0) (allF (v 3))).mpr
    trivial
  · apply (s.fact_env extra H 0 0).mpr
    trivial
  · apply (s.fact_env extra H ((v 0)+1) (ProofCoding.join (v 3) (v 1))).mpr
    trivial
  · apply (s.fact_lookup extra H ((v 0)+1) (ProofCoding.join (v 3) (v 1)) (v 0) (v 3)).mpr
    intro u
    simp
  · apply (s.fact_lookup extra H ((v 0)+1) (ProofCoding.join (v 4) (v 1)) (v 2) (v 3)).mpr
    have h0 := (s.fact_lookup extra H (v 0) (v 1) (v 2) (v 3)).mp body.1
    have c0 : (v 2) < (v 0) := conds.1
    intro u
    rw [assignment_join,Function.update_of_ne c0.ne,h0 u]
  · apply (s.fact_plug extra H (v 0) (v 1) (vr (v 2)) (v 3)).mpr
    have h0 := (s.fact_lookup extra H (v 0) (v 1) (v 2) (v 3)).mp body.1
    intro u
    rw [tm_vr,h0 u]
  · apply (s.fact_plug extra H (v 0) (v 1) (sh (v 3)) (sh (v 4))).mpr
    have h0 := (s.fact_plug extra H (v 0) (v 1) (v 3) (v 4)).mp body.1
    intro u
    rw [tm_sh,tm_sh,h0 u]
  · apply (s.fact_node extra H (eqG (v 3) (v 4))).mpr
    trivial
  · apply (s.fact_node extra H (memG (v 3) (v 4))).mpr
    trivial
  · apply (s.fact_node extra H (holds (v 0) (v 3) (v 1))).mpr
    trivial

private theorem branch_sound (r : Rule) (hr : r ∈ Program.branchRules)
    (v : ℕ → ℕ) (conds : Guards v r.tests) (body : s.tracked extra H v r.body) :
    s.fact extra H (Expr.eval v r.head) := by
  classical
  simp only [Program.branchRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply (s.fact_freshT extra H (v 0) (vr (v 1))).mpr
    have c0 : (v 0) < (v 1) := conds.1
    intro u y
    rw [tm_vr,tm_vr,Function.update_of_ne c0.ne']
  · apply (s.fact_freshT extra H (v 0) (vr (v 1))).mpr
    have c0 : (v 1) < (v 0) := conds.1
    intro u y
    rw [tm_vr,tm_vr,Function.update_of_ne c0.ne]
  · apply (s.fact_freshT extra H (v 0) (sh (v 2))).mpr
    have h0 := (s.fact_freshT extra H (v 0) (v 2)).mp body.1
    intro u y
    rw [tm_sh,tm_sh,h0 u y]
  · apply (s.fact_freshE extra H (v 0) 0).mpr
    intro u y n
    simp
  · apply (s.fact_freshE extra H (v 0) (ProofCoding.join (v 2) (v 6))).mpr
    have h0 := (s.fact_freshT extra H (v 0) (v 2)).mp body.1
    have h1 := (s.fact_freshE extra H (v 0) (v 6)).mp body.2.1
    intro u y n
    cases n with
    | zero => rfl
    | succ n => rw [assignment_join,assignment_join,h0 u y,h1 u y n]
  · apply (s.fact_freshN extra H (v 0) (eqG (v 2) (v 3))).mpr
    have h0 := (s.fact_freshT extra H (v 0) (v 2)).mp body.1
    have h1 := (s.fact_freshT extra H (v 0) (v 3)).mp body.2.1
    constructor
    · intro u y
      rw [sat_eqG,sat_eqG,h0 u y,h1 u y]
    · intro n p w e
      simp [eqG,holds] at e
  · apply (s.fact_freshN extra H (v 0) (memG (v 2) (v 3))).mpr
    have h0 := (s.fact_freshT extra H (v 0) (v 2)).mp body.1
    have h1 := (s.fact_freshT extra H (v 0) (v 3)).mp body.2.1
    constructor
    · intro u y
      rw [sat_memG,sat_memG,h0 u y,h1 u y]
    · intro n p w e
      simp [memG,holds] at e
  · apply (s.fact_freshN extra H (v 0) (holds (v 4) (v 5) (v 6))).mpr
    have h0 := (s.fact_freshE extra H (v 0) (v 6)).mp body.1
    constructor
    · intro u y
      rw [sat_holds,sat_holds,h0 u y (v 4)]
    · intro n p w e
      have he := (tag_eq_tag.mp e).2
      have ew : v 6 = w := (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).1
      rw [← ew]
      exact h0
  · apply (s.fact_freshG extra H (v 0) 0).mpr
    exact ⟨s.safe_zero _,fun _ _ _ => s.fits_zero _⟩
  · apply (s.fact_freshG extra H (v 0) (ProofCoding.join (ProofCoding.join (v 8) (v 9)) (v 7))).mpr
    have h0 := (s.fact_freshN extra H (v 0) (v 9)).mp body.1
    have h1 := (s.fact_freshG extra H (v 0) (v 7)).mp body.2.1
    exact s.add_fresh (v 0) (v 8) (v 9) (v 7) h0 h1
  · apply (s.fact_has extra H (push (v 8) (v 9) (v 7)) (v 8) (v 9)).mpr
    exact ⟨fun u hu => ((s.fits_push _ _ _ _).mp hu).1,
      fun i hi => ((s.safe_push _ _ _ _).mp hi).1⟩
  · apply (s.fact_has extra H (ProofCoding.join (v 2) (v 7)) (v 8) (v 9)).mpr
    have h0 := (s.fact_has extra H (v 7) (v 8) (v 9)).mp body.1
    exact ⟨fun u hu => h0.1 u ((s.fits_join _ _ _).mp hu).2,
      fun i hi => h0.2 i ((s.safe_join _ _ _).mp hi).2⟩

/- Evaluation of the rule constructors, one constructor at a time. -/
private theorem ev_vr (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.vr a) =
    vr (Expr.eval v a) := rfl
private theorem ev_sh (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.sh a) =
    sh (Expr.eval v a) := rfl
private theorem ev_fals (v : ℕ → ℕ) : Expr.eval v Program.fals = fals := rfl
private theorem ev_eqn (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.eqn a b) =
    eqn (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_mem (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.mem a b) =
    mem (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_imp (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.imp a b) =
    imp (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_allF (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.allF a) =
    allF (Expr.eval v a) := rfl
private theorem ev_eqG (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.eqG a b) =
    eqG (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_memG (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.memG a b) =
    memG (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_holds (v : ℕ → ℕ) (a b c : Expr) : Expr.eval v (Program.holds a b c) =
    holds (Expr.eval v a) (Expr.eval v b) (Expr.eval v c) := rfl
private theorem ev_push (v : ℕ → ℕ) (a b c : Expr) : Expr.eval v (Program.push a b c) =
    push (Expr.eval v a) (Expr.eval v b) (Expr.eval v c) := rfl
private theorem ev_entry (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.entry a) =
    entry (Expr.eval v a) := rfl
private theorem ev_term (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.term a) =
    term (Expr.eval v a) := rfl
private theorem ev_localTerm (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.localTerm a b) =
    localTerm (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_form (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.form a b) =
    form (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_env (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.env a b) =
    env (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_lookup (v : ℕ → ℕ) (a b c d : Expr) : Expr.eval v (Program.lookup a b c d) =
    lookup (Expr.eval v a) (Expr.eval v b) (Expr.eval v c) (Expr.eval v d) := rfl
private theorem ev_plug (v : ℕ → ℕ) (a b c d : Expr) : Expr.eval v (Program.plug a b c d) =
    plug (Expr.eval v a) (Expr.eval v b) (Expr.eval v c) (Expr.eval v d) := rfl
private theorem ev_node (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.node a) =
    node (Expr.eval v a) := rfl
private theorem ev_freshT (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.freshT a b) =
    freshT (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_freshE (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.freshE a b) =
    freshE (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_freshN (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.freshN a b) =
    freshN (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_freshG (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.freshG a b) =
    freshG (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_has (v : ℕ → ℕ) (a b c : Expr) : Expr.eval v (Program.has a b c) =
    has (Expr.eval v a) (Expr.eval v b) (Expr.eval v c) := rfl
private theorem ev_ax (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.ax a) =
    ax (Expr.eval v a) := rfl
private theorem ev_closes (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (Program.closes a b) =
    closes (Expr.eval v a) (Expr.eval v b) := rfl
private theorem ev_q (v : ℕ → ℕ) (i : ℕ) : Expr.eval v (Program.q i) = v i := rfl
private theorem ev_k (v : ℕ → ℕ) (i : ℕ) : Expr.eval v (Program.k i) = i := rfl
private theorem ev_inc (v : ℕ → ℕ) (a : Expr) : Expr.eval v (Program.inc a) = Expr.eval v a + 1 := rfl
private theorem ev_pair (v : ℕ → ℕ) (a b : Expr) : Expr.eval v (.pair a b) =
    ProofCoding.join (Expr.eval v a) (Expr.eval v b) := rfl

private theorem logical_sound (r : Rule) (hr : r ∈ Program.logicalRules)
    (v : ℕ → ℕ) (conds : Guards v r.tests) (body : s.tracked extra H v r.body) :
    s.fact extra H (Expr.eval v r.head) := by
  classical
  simp only [Program.logicalRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Program.rule,tracked,ev_vr,ev_sh,ev_fals,ev_eqn,ev_mem,ev_imp,ev_allF,ev_eqG,ev_memG,ev_holds,ev_push,ev_entry,ev_term,ev_localTerm,ev_form,ev_env,ev_lookup,ev_plug,ev_node,ev_freshT,ev_freshE,ev_freshN,ev_freshG,ev_has,ev_ax,ev_closes,ev_q,ev_k,ev_inc,ev_pair] at body ⊢
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (v 0)).mp body.1
    have h1 := (s.fact_has extra H (v 6) 0 (v 0)).mp body.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p1 := s.negH h1 hu
    exact p1 p0
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h1 := (s.fact_closes extra H (v 7) (push 1 (v 0) (v 6))).mp body.2.1
    have h2 := (s.fact_closes extra H (v 7) (push 0 (v 0) (v 6))).mp body.2.2.1
    intro hd u hu
    by_cases e : s.sat u (v 0)
    · exact h1 hd u ((s.fits_push _ _ _ _).mpr ⟨⟨fun _ => e, by simp⟩, hu⟩)
    · exact h2 hd u ((s.fits_push _ _ _ _).mpr ⟨⟨by simp,fun _ => e⟩,hu⟩)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 0 (holds (v 4) (allF (v 9)) (v 5))).mp body.1
    have h1 := (s.fact_freshG extra H (v 8) (v 6)).mp body.2.1
    have h2 := (s.fact_closes extra H (v 7) (push 0 (holds ((v 4)+1) (v 9) (ProofCoding.join (vr (v 8)) (v 5))) (v 6))).mp body.2.2.1
    exact s.witness extra (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) h0 h1 h2
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_ax extra H (v 0)).mp body.1
    have h1 := (s.fact_has extra H (v 6) 0 (entry (v 0))).mp body.2.1
    intro hd u hu
    have p1 := s.negH h1 hu
    exact p1 ((s.sat_entry _ _).mpr h0)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 0 (eqG (v 0) (v 0))).mp body.1
    intro hd u hu
    have p0 := s.negH h0 hu
    exact p0 ((s.sat_eqG _ _ _).mpr rfl)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (eqG (v 0) (v 1))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 0 (eqG (v 1) (v 0))).mp body.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p1 := s.negH h1 hu
    rw [sat_eqG] at p0 p1
    exact p1 p0.symm
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (eqG (v 0) (v 1))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 1 (eqG (v 1) (v 2))).mp body.2.1
    have h2 := (s.fact_has extra H (v 6) 0 (eqG (v 0) (v 2))).mp body.2.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p1 := s.pos h1 hu
    have p2 := s.negH h2 hu
    rw [sat_eqG] at p0 p1 p2
    exact p2 (p0.trans p1)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (eqG (v 0) (v 1))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 0 (eqG (sh (v 0)) (sh (v 1)))).mp body.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p1 := s.negH h1 hu
    rw [sat_eqG] at p0 p1
    exact p1 (by rw [tm_sh,tm_sh,p0])
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (memG (v 0) (v 1))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 0 (memG (v 2) (v 3))).mp body.2.1
    have h2 := (s.fact_has extra H (v 6) 1 (eqG (v 0) (v 2))).mp body.2.2.1
    have h3 := (s.fact_has extra H (v 6) 1 (eqG (v 1) (v 3))).mp body.2.2.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p1 := s.negH h1 hu
    have p2 := s.pos h2 hu
    have p3 := s.pos h3 hu
    rw [sat_eqG] at p2 p3
    rw [sat_memG] at p0 p1
    exact p1 (by rwa [← p2,← p3])
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (holds (v 4) fals (v 5))).mp body.1
    intro hd u hu
    have p0 := s.pos h0 hu
    rw [sat_holds, fm_fals] at p0
    exact p0
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (holds (v 4) (eqn (v 0) (v 1)) (v 5))).mp body.1
    have h1 := (s.fact_plug extra H (v 4) (v 5) (v 0) (v 2)).mp body.2.1
    have h2 := (s.fact_plug extra H (v 4) (v 5) (v 1) (v 3)).mp body.2.2.1
    have h3 := (s.fact_has extra H (v 6) 0 (eqG (v 2) (v 3))).mp body.2.2.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p3 := s.negH h3 hu
    rw [sat_holds,fm_eqn,h1 u,h2 u] at p0
    exact p3 ((s.sat_eqG _ _ _).mpr p0)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 0 (holds (v 4) (eqn (v 0) (v 1)) (v 5))).mp body.1
    have h1 := (s.fact_plug extra H (v 4) (v 5) (v 0) (v 2)).mp body.2.1
    have h2 := (s.fact_plug extra H (v 4) (v 5) (v 1) (v 3)).mp body.2.2.1
    have h3 := (s.fact_has extra H (v 6) 1 (eqG (v 2) (v 3))).mp body.2.2.2.1
    intro hd u hu
    have p0 := s.negH h0 hu
    have p3 := s.pos h3 hu
    rw [sat_holds,fm_eqn,h1 u,h2 u] at p0
    exact p0 ((s.sat_eqG _ _ _).mp p3)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (holds (v 4) (mem (v 0) (v 1)) (v 5))).mp body.1
    have h1 := (s.fact_plug extra H (v 4) (v 5) (v 0) (v 2)).mp body.2.1
    have h2 := (s.fact_plug extra H (v 4) (v 5) (v 1) (v 3)).mp body.2.2.1
    have h3 := (s.fact_has extra H (v 6) 0 (memG (v 2) (v 3))).mp body.2.2.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p3 := s.negH h3 hu
    rw [sat_holds,fm_mem,h1 u,h2 u] at p0
    exact p3 ((s.sat_memG _ _ _).mpr p0)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 0 (holds (v 4) (mem (v 0) (v 1)) (v 5))).mp body.1
    have h1 := (s.fact_plug extra H (v 4) (v 5) (v 0) (v 2)).mp body.2.1
    have h2 := (s.fact_plug extra H (v 4) (v 5) (v 1) (v 3)).mp body.2.2.1
    have h3 := (s.fact_has extra H (v 6) 1 (memG (v 2) (v 3))).mp body.2.2.2.1
    intro hd u hu
    have p0 := s.negH h0 hu
    have p3 := s.pos h3 hu
    rw [sat_holds,fm_mem,h1 u,h2 u] at p0
    exact p0 ((s.sat_memG _ _ _).mp p3)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (holds (v 4) (imp (v 9) (v 10)) (v 5))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 1 (holds (v 4) (v 9) (v 5))).mp body.2.1
    have h2 := (s.fact_has extra H (v 6) 0 (holds (v 4) (v 10) (v 5))).mp body.2.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p1 := s.pos h1 hu
    have p2 := s.negH h2 hu
    rw [sat_holds,fm_imp] at p0
    rw [sat_holds] at p1 p2
    exact p2 (p0 p1)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 0 (holds (v 4) (imp (v 9) (v 10)) (v 5))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 0 (holds (v 4) (v 9) (v 5))).mp body.2.1
    intro hd u hu
    have p0 := s.negH h0 hu
    have p1 := s.negH h1 hu
    rw [sat_holds,fm_imp] at p0
    rw [sat_holds] at p1
    exact p0 (fun a => (p1 a).elim)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 0 (holds (v 4) (imp (v 9) (v 10)) (v 5))).mp body.1
    have h1 := (s.fact_has extra H (v 6) 1 (holds (v 4) (v 10) (v 5))).mp body.2.1
    intro hd u hu
    have p0 := s.negH h0 hu
    have p1 := s.pos h1 hu
    rw [sat_holds,fm_imp] at p0
    rw [sat_holds] at p1
    exact p0 (fun _ => p1)
  · apply (s.fact_closes extra H (v 7) (v 6)).mpr
    have h0 := (s.fact_has extra H (v 6) 1 (holds (v 4) (allF (v 9)) (v 5))).mp body.1
    have h2 := (s.fact_has extra H (v 6) 0 (holds ((v 4)+1) (v 9) (ProofCoding.join (v 0) (v 5)))).mp body.2.2.1
    intro hd u hu
    have p0 := s.pos h0 hu
    have p2 := s.negH h2 hu
    rw [sat_holds,fm_allF] at p0
    rw [sat_holds,assignment_join] at p2
    exact p2 (p0 _)

/-- Soundness for the full common part of both proof programs. -/
theorem shared_sound (r : Rule) (hr : r ∈ Program.shared) (v : ℕ → ℕ)
    (tests : ∀ t ∈ r.tests, Expr.eval v t.1 < Expr.eval v t.2)
    (prev : ∀ e ∈ r.body, s.fact extra H (Expr.eval v e)) :
    s.fact extra H (Expr.eval v r.head) := by
  have body := s.track extra H v r.body prev
  have side := guards_of v r.tests tests
  rw [Program.shared,List.mem_append,List.mem_append] at hr
  rcases hr with ((hs | hb) | hl)
  · exact s.syntax_sound extra H r hs v side body
  · exact s.branch_sound extra H r hb v side body
  · exact s.logical_sound extra H r hl v side body

end
end ProofCoding.Num.Sem
