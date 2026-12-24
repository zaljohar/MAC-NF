import ProofCoding.InternalHorn
import ProofCoding.Order
import ProofCoding.Program

/-!
# Bounding rule witnesses by the facts in a certificate

Both programs use tests whose variables occur in a head or a premise
under pairs and sums. Such a variable is at most the value of that fact.
Clipping all assignments at the fact cap therefore preserves every test.
It also preserves every bounded fact, including a product with a zero
factor. Sequence parameters and line indices are left unchanged.
-/

noncomputable section
namespace ProofCoding.Internal
open BoffaF.Obstruction

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Variables whose values are bounded by the value of the expression
independently of any other factor. -/
def visible : Expr → List ℕ
  | .var i => [i]
  | .lit _ => []
  | .pair x y => visible x ++ visible y
  | .add x y => visible x ++ visible y
  | .mul _ _ => []

/-- The tests are examined first. A rule with no tests imposes no
visibility requirement on its formula templates. -/
def visibleTests (r : Rule) : Bool :=
  r.tests.all fun u =>
    (u.1.vars ++ u.2.vars).all fun k =>
      decide (k ∈ visible r.head ++ r.body.flatMap visible)

private theorem shared_visible : Program.shared.all visibleTests = true := by
  decide

theorem nf_visible : Program.nfRules.all visibleTests = true := by
  rw [Program.nfRules,List.all_append,shared_visible] <;> rfl

theorem b_visible : Program.bRules.all visibleTests = true := by
  simp only [Program.bRules,List.all_append,shared_visible] <;> decide

variable (D : BM)

theorem visible_le (v : ℕ → NatIn D) (e : Expr) {k : ℕ}
    (h : k ∈ visible e) : v k ≤ expr D v e := by
  induction e with
  | var j =>
    have eq : k = j := List.mem_singleton.mp h
    subst j
    exact le_rfl
  | lit => simp [visible] at h
  | mul => simp [visible] at h
  | pair x y ix iy =>
    rw [visible] at h
    rcases List.mem_append.mp h with g | g
    · exact (ix g).trans (le_pair_left D (expr D v x) (expr D v y))
    · exact (iy g).trans (le_pair_right D (expr D v x) (expr D v y))
  | add x y ix iy =>
    rw [visible] at h
    rcases List.mem_append.mp h with g | g
    · exact (ix g).trans (le_add_right D (expr D v x) (expr D v y))
    · exact (iy g).trans (le_add_left D (expr D v x) (expr D v y))

private theorem factor_le {x y : NatIn D} (h : x ≠ (NatIn.clock D).zero) :
    y ≤ mul D x y := by
  have pos := lt_of_le_of_ne (NatIn.zero_le x) h.symm
  have step := mul_mono D ((succ_le D _ _).mpr pos) y
  rw [succ_mul,zero_mul,zero_add] at step
  exact step

def clip (v : ℕ → NatIn D) (t : NatIn D) (k : ℕ) := min (v k) t

/-- A bounded expression retains its value after clipping. No positivity
assumption about factors is needed. -/
theorem expr_clip (v : ℕ → NatIn D) (t : NatIn D) (e : Expr)
    (h : expr D v e ≤ t) : expr D (clip D v t) e = expr D v e := by
  induction e with
  | var k => exact min_eq_left h
  | lit => rfl
  | pair x y ix iy =>
    have hx : expr D v x ≤ t := (le_pair_left D (expr D v x) (expr D v y)).trans h
    have hy : expr D v y ≤ t := (le_pair_right D (expr D v x) (expr D v y)).trans h
    exact congrArg₂ (pair D) (ix hx) (iy hy)
  | add x y ix iy =>
    have hx : expr D v x ≤ t := (le_add_right D (expr D v x) (expr D v y)).trans h
    have hy : expr D v y ≤ t := (le_add_left D (expr D v x) (expr D v y)).trans h
    exact congrArg₂ (add D) (ix hx) (iy hy)
  | mul x y ix iy =>
    change mul D (expr D v x) (expr D v y) ≤ t at h
    change mul D (expr D (clip D v t) x) (expr D (clip D v t) y) =
      mul D (expr D v x) (expr D v y)
    by_cases hx : expr D v x = (NatIn.clock D).zero
    · have hx' := ix (hx.trans_le (NatIn.zero_le t))
      rw [hx',hx,zero_mul,zero_mul]
    by_cases hy : expr D v y = (NatIn.clock D).zero
    · have hy' := iy (hy.trans_le (NatIn.zero_le t))
      rw [hy',hy,mul_zero,mul_zero]
    have left : expr D v x ≤ mul D (expr D v x) (expr D v y) := by
      rw [mul_comm]
      exact factor_le D hy
    exact congrArg₂ (mul D) (ix (left.trans h)) (iy ((factor_le D hx).trans h))

theorem guards_clip {r : Rule} (valid : visibleTests r = true)
    (v : ℕ → NatIn D) (t : NatIn D) (head : expr D v r.head ≤ t)
    (body : ∀ e ∈ r.body, expr D v e ≤ t)
    (tests : ∀ u ∈ r.tests, expr D v u.1 < expr D v u.2) :
    ∀ u ∈ r.tests, expr D (clip D v t) u.1 < expr D (clip D v t) u.2 := by
  intro u hu
  unfold visibleTests at valid
  have uses := List.all_eq_true.mp valid u hu
  have same (k : ℕ) (hk : k ∈ u.1.vars ++ u.2.vars) : clip D v t k = v k := by
    have hk' : k ∈ visible r.head ++ r.body.flatMap visible :=
      of_decide_eq_true (List.all_eq_true.mp uses k hk)
    unfold clip
    apply min_eq_left
    rcases List.mem_append.mp hk' with m | m
    · exact (visible_le D v r.head m).trans head
    · obtain ⟨e,he,occ⟩ := List.mem_flatMap.mp m
      exact (visible_le D v e occ).trans (body e he)
  rw [expr_congr D u.1 (v := clip D v t) (w := v)
        (fun k hk => same k (List.mem_append.mpr (.inl hk))),
      expr_congr D u.2 (v := clip D v t) (w := v)
        (fun k hk => same k (List.mem_append.mpr (.inr hk)))]
  exact tests u hu

theorem recapped {rules : List Rule} (ok : rules.all visibleTests = true)
    {goal p t : NatIn D}
    (h : ∃ a b n, beta D a b n goal ∧
      ∀ i ≤ n, Step D rules p a b i ∧ ∃ y ≤ t, beta D a b i y) :
    Capped D rules goal t := by
  obtain ⟨a,b,n,last,steps⟩ := h
  have bounded {i y : NatIn D} (hi : i ≤ n) (hy : beta D a b i y) : y ≤ t := by
    obtain ⟨z,hz,eq⟩ := (steps i hi).2
    exact (beta_unique D hy eq).trans_le hz
  refine ⟨a,b,n,last,?_⟩
  intro i hi
  refine ⟨?_,(steps i hi).2⟩
  obtain ⟨r,hr,v,_,head,tests,body⟩ := (steps i hi).1
  have top := bounded hi head
  have prev (e : Expr) (he : e ∈ r.body) : expr D v e ≤ t := by
    obtain ⟨j,hj,row⟩ := body e he
    exact bounded (hj.le.trans hi) row
  refine ⟨r,hr,clip D v t,fun _ _ => min_le_right _ _,?_,
    guards_clip D (List.all_eq_true.mp ok r hr) v t top prev tests,?_⟩
  · rw [expr_clip D v t r.head top]
    exact head
  · intro e he
    rw [expr_clip D v t e (prev e he)]
    exact body e he

theorem nf_recapped {goal p t : NatIn D}
    (h : ∃ a b n, beta D a b n goal ∧
      ∀ i ≤ n, Step D Program.nfRules p a b i ∧ ∃ y ≤ t, beta D a b i y) :
    Capped D Program.nfRules goal t :=
  recapped D nf_visible h

theorem b_recapped {goal p t : NatIn D}
    (h : ∃ a b n, beta D a b n goal ∧
      ∀ i ≤ n, Step D Program.bRules p a b i ∧ ∃ y ≤ t, beta D a b i y) :
    Capped D Program.bRules goal t :=
  recapped D b_visible h

end ProofCoding.Internal
end
