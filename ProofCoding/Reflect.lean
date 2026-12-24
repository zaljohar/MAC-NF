import ProofCoding.Emit
import ProofCoding.AxSound

/-!
# Reflection of the numerical source program

The invariant below is a simultaneous interpretation of every fact in
a derivation. In particular a successful query must refute the negation
of the *same* arithmetic instance whose number was supplied by the caller.
The syntactic uniqueness results are used before appealing to tableau
completeness. All the proofs here concern actual natural numbers.
-/
namespace ProofCoding.Num
open FirstOrder Language StrictHomogeneity BoffaF.Obstruction

noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

namespace Reflection

attribute [local irreducible] ProofCoding.join

def Upper (s : Sem) : ℕ → List ℕ → Prop
  | 27, [x,a,b] => x = Nat.pair a b
  | 28, [m,x,i,p] => TG m x i p
  | 29, [m,x,p] => FG m x p
  | 30, [i,t] => t = numberCode i
  | 31, [a,n] => ∀ F : PA.Predicate, PA.Naming.code F = a →
      ¬ s.TrueAt (quoteB (PA.Naming.instanceOf F n).not)
  | _, _ => True

variable (s : Sem)

def OK := s.fact s.TrueAt (AxSound.Aux (Upper s))

private theorem upper {i : ℕ} (xs : List ℕ) (hi : 26 < i) :
    OK s (tag i xs) ↔ Upper s i xs :=
  (s.fact_other s.TrueAt (AxSound.Aux (Upper s)) (xs := xs) (by omega : 23 < i)).trans
    (AxSound.Aux_other (Upper s) hi)

theorem okUnpack (x a b : ℕ) : OK s (unpack x a b) ↔ x = Nat.pair a b :=
  upper s (i := 27) [x,a,b] (by decide)

theorem okT (m x i p : ℕ) : OK s (graphT m x i p) ↔ TG m x i p :=
  upper s (i := 28) [m,x,i,p] (by decide)

theorem okF (m x p : ℕ) : OK s (graphF m x p) ↔ FG m x p :=
  upper s (i := 29) [m,x,p] (by decide)

theorem okNum (i t : ℕ) : OK s (numeral i t) ↔ t = numberCode i :=
  upper s (i := 30) [i,t] (by decide)

theorem okSolves (a n : ℕ) : OK s (solves a n) ↔
    ∀ F : PA.Predicate, PA.Naming.code F = a →
      ¬ s.TrueAt (quoteB (PA.Naming.instanceOf F n).not) :=
  upper s (i := 31) [a,n] (by decide)

theorem okCloses (d g : ℕ) : OK s (closes d g) ↔ s.Closed s.TrueAt d g :=
  s.fact_closes s.TrueAt (AxSound.Aux (Upper s)) d g

private def Body (v : ℕ → ℕ) : List Expr → Prop
  | [] => True
  | e :: es => OK s (Expr.eval v e) ∧ Body v es

private theorem body_of (v : ℕ → ℕ) (es : List Expr)
    (h : ∀ e ∈ es, OK s (Expr.eval v e)) : Body s v es := by
  induction es with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem guards (v : ℕ → ℕ) (ts : List (Expr × Expr))
    (h : ∀ t ∈ ts, Expr.eval v t.1 < Expr.eval v t.2) : Guards v ts := by
  induction ts with
  | nil => trivial
  | cons x xs ih =>
    exact ⟨h x List.mem_cons_self,ih (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

private theorem pairing (r : Rule) (hr : r ∈ Program.pairingRules) (v : ℕ → ℕ)
    (g : Guards v r.tests) : OK s (Expr.eval v r.head) := by
  simp only [Program.pairingRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · have h : v 0 < v 1 := g.1
    apply (okUnpack s (v 1 * v 1 + v 0) (v 0) (v 1)).mpr
    rw [Nat.pair,if_pos h]
  · have h : v 1 < v 0 + 1 := g.1
    apply (okUnpack s (v 0 * v 0 + v 0 + v 1) (v 0) (v 1)).mpr
    rw [Nat.pair,if_neg (by omega : ¬ v 0 < v 1)]

private theorem interpret_rule (r : Rule) (hr : r ∈ Program.interpretationRules)
    (v : ℕ → ℕ) (g : Guards v r.tests) (b : Body s v r.body) :
    OK s (Expr.eval v r.head) := by
  simp only [Program.interpretationRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have e := (okUnpack s (v 1) 0 (v 3)).mp b.1
    apply (okT s (v 0) (v 1) (v 2) (eqn (vr (v 3)) (vr (v 2)))).mpr
    rw [e]
    exact TG.var g.1
  · have e := (okUnpack s (v 1) 1 0).mp b.1
    apply (okT s (v 0) (v 1) (v 2) (Expr.eval v
      (Program.atLevels PA.Translation.emptyF ![Program.q 2] (Program.q 0)))).mpr
    rw [evalOne,e]
    exact TG.zero
  · have e := (okUnpack s (v 1) 2 (v 3)).mp b.1
    have h := (okT s (v 0+1) (v 3) (v 0) (v 4)).mp b.2.1
    apply (okT s (v 0) (v 1) (v 2) (Expr.eval v
      (Program.sucGraph (Program.q 0) (Program.q 2) (Program.q 4)))).mpr
    rw [evalSuc,e]
    exact TG.succ h
  · have e := (okUnpack s (v 1) 3 (v 3)).mp b.1
    have f := (okUnpack s (v 3) (v 6) (v 7)).mp b.2.1
    have h := (okT s (v 0+1+1) (v 6) (v 0) (v 4)).mp b.2.2.1
    have k := (okT s (v 0+1+1) (v 7) (v 0+1) (v 5)).mp b.2.2.2.1
    apply (okT s (v 0) (v 1) (v 2) (Expr.eval v (Program.binaryGraph
      PA.Translation.plusF (Program.q 0) (Program.q 2) (Program.q 4) (Program.q 5)))).mpr
    rw [evalBin,e,f]
    exact TG.plus h k
  · have e := (okUnpack s (v 1) 4 (v 3)).mp b.1
    have f := (okUnpack s (v 3) (v 6) (v 7)).mp b.2.1
    have h := (okT s (v 0+1+1) (v 6) (v 0) (v 4)).mp b.2.2.1
    have k := (okT s (v 0+1+1) (v 7) (v 0+1) (v 5)).mp b.2.2.2.1
    apply (okT s (v 0) (v 1) (v 2) (Expr.eval v (Program.binaryGraph
      PA.Translation.timesF (Program.q 0) (Program.q 2) (Program.q 4) (Program.q 5)))).mpr
    rw [evalBin,e,f]
    exact TG.times h k
  · have e := (okUnpack s (v 1) 0 0).mp b.1
    apply (okF s (v 0) (v 1) fals).mpr
    rw [e]
    exact FG.bot
  · have e := (okUnpack s (v 1) 1 (v 3)).mp b.1
    have f := (okUnpack s (v 3) (v 6) (v 7)).mp b.2.1
    have h := (okT s (v 0+1) (v 6) (v 0) (v 4)).mp b.2.2.1
    have k := (okT s (v 0+1) (v 7) (v 0) (v 5)).mp b.2.2.2.1
    apply (okF s (v 0) (v 1) (Expr.eval v
      (Program.eqGraph (Program.q 0) (Program.q 4) (Program.q 5)))).mpr
    rw [evalEqGraph,e,f]
    exact FG.equal h k
  · have e := (okUnpack s (v 1) 2 (v 3)).mp b.1
    have f := (okUnpack s (v 3) (v 6) (v 7)).mp b.2.1
    have h := (okF s (v 0) (v 6) (v 4)).mp b.2.2.1
    have k := (okF s (v 0) (v 7) (v 5)).mp b.2.2.2.1
    apply (okF s (v 0) (v 1) (imp (v 4) (v 5))).mpr
    rw [e,f]
    exact FG.imp h k
  · have e := (okUnpack s (v 1) 3 (v 3)).mp b.1
    have h := (okF s (v 0+1) (v 3) (v 4)).mp b.2.1
    apply (okF s (v 0) (v 1) (Expr.eval v
      (Program.allNum (Program.q 0) (Program.q 4)))).mpr
    rw [evalAllNum,e]
    exact FG.all h
  · exact (okNum s 0 (v 8)).mpr ((okUnpack s (v 8) 1 0).mp b.1)
  · have h := (okNum s (v 2) (v 8)).mp b.1
    have e := (okUnpack s (v 9) 2 (v 8)).mp b.2.1
    rw [h] at e
    exact (okNum s (v 2+1) (v 9)).mpr e

theorem query_sound {a n t p z : ℕ}
    (hf : FG 1 a p) (hn : t = numberCode n) (ht : TG 2 t 1 z)
    (hg : s.Closed s.TrueAt (negInstance p z) 0) : OK s (solves a n) := by
  apply (okSolves s a n).mpr
  intro F he
  obtain ⟨w,hw,eq⟩ := instance_graph F n
  rw [← he] at hf
  rw [hn] at ht
  rw [eq,← hf.unique (formula_graph F),← ht.unique hw]
  exact s.closed_zero hg

private theorem query (r : Rule) (hr : r ∈ Program.queryRules)
    (v : ℕ → ℕ) (b : Body s v r.body) : OK s (Expr.eval v r.head) := by
  simp only [Program.queryRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · apply (okCloses s (v 5) (v 6)).mpr
    have e : Expr.eval v (Program.has (Program.q 6) (Program.k 0) (Program.entry (Program.q 5))) =
        has (v 6) 0 (entry (v 5)) := by
      simp only [Program.has,Program.entry,Program.holds,Program.tag,Program.tup,Program.q,
        Program.k,Expr.eval,List.foldr,has,entry,holds,tag,tup]
    have b1 : OK s (Expr.eval v (Program.has (Program.q 6) (Program.k 0)
      (Program.entry (Program.q 5)))) := b.1
    rw [e] at b1
    exact s.extra_close (H := AxSound.Aux (Upper s)) (v 5) (v 6) b1
  · have hf := (okF s 1 (v 0) (v 3)).mp b.1
    have hn := (okNum s (v 1) (v 2)).mp b.2.1
    have ht := (okT s 2 (v 2) 1 (v 4)).mp b.2.2.1
    have hg := (okCloses s (Expr.eval v
      (Program.negInstance (Program.q 3) (Program.q 4))) 0).mp b.2.2.2.1
    rw [evalNeg] at hg
    exact query_sound s hf hn ht hg

theorem invariant (hb : ∀ φ ∈ B, s.TrueAt (quoteB φ)) {x : ℕ}
    (h : Derives Program.bRules x) : OK s x := by
  induction h with
  | step r hr v tests _ ih =>
    simp only [Program.bRules,List.mem_append] at hr
    rcases hr with ((((hs | hd) | hf) | hp) | hi) | hq
    · exact s.shared_sound s.TrueAt (AxSound.Aux (Upper s)) r hs v tests ih
    · exact AxSound.separation s hb s.TrueAt (Upper s) r hd v tests ih
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hf
      exact AxSound.fixed s hb s.TrueAt (AxSound.Aux (Upper s)) e he v
    · exact pairing s r hp v (guards v r.tests tests)
    · exact interpret_rule s r hi v (guards v r.tests tests) (body_of s v r.body ih)
    · exact query s r hq v (body_of s v r.body ih)

end Reflection

open Reflection

theorem reflect_instance (F : PA.Predicate) (n : ℕ)
    (h : D (solves (PA.Naming.code F) n)) : ProvesB (PA.Naming.instanceOf F n) := by
  apply (proves_iff_models _).mpr
  intro M
  have ok := invariant (AxSound.model M) (AxSound.hB M) h
  have no := (okSolves (AxSound.model M) (PA.Naming.code F) n).mp ok F rfl
  by_contra bad
  exact no ((AxSound.true_iff M _).mpr ((Sentence.realize_not _).mpr bad))

theorem source_instances (F : PA.Predicate) (n : ℕ) :
    (∃ p : ℕ, Program.source.Realize ![PA.Naming.code F,n,p]) ↔
      ProvesB (PA.Naming.instanceOf F n) :=
  (Program.source_meaning _ _).trans ⟨reflect_instance F n,emit_instance F n⟩

end
end ProofCoding.Num
