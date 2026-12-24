import BoffaF.Comparison
import BoffaF.Operations
import BoffaF.Towers

/-!
# Towers from arbitrary indices of the internal chain

The proof first shifts the internal graph by the model's addition. This
matters because a tower of height k starting at a nonstandard i cannot be
constructed by an external iteration of length i+k.
-/

namespace BoffaF.Obstruction.Chain
open StrictHomogeneity StrictHomogeneity.DefinableMaps
open StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
open NatIn

variable {D : BM} (c : Chain D)

noncomputable def tail (i m : NatIn D) := c.classes ((PA.addition D).run i m)

theorem tail_zero (i : NatIn D) : c.tail i (clock D).zero = c.classes i := by
  rw [tail,(PA.addition D).run_zero]
  rfl

theorem tail_step (i m : NatIn D) :
    powerEdge c.base c.r (c.tail i m) (c.tail i ((clock D).next m)) := by
  unfold tail
  rw [(PA.addition D).run_next]
  exact c.step _

theorem nonempty_members (i : NatIn D) :
    ∀ x ∈ c.classes i, ∃ z, MemB D z x := by
  by_cases z : i = (clock D).zero
  · rw [z]
    exact c.start_nonempty
  obtain ⟨m,rfl⟩ := (clock D).pred i z
  intro x hx
  obtain ⟨a,b,p,_,_,_,eq,hp,hb⟩ := c.step m
  unfold classes at hx
  rw [eq] at hx
  obtain ⟨g,hg⟩ := eqCardTrans c.base hx.2 hb
  obtain ⟨y,⟨hy,_⟩,_⟩ := hg.2 a ((hp a).2 (fun _ h => h))
  exact ⟨y,hy⟩

theorem tail_nonempty (i : NatIn D) :
    ∀ x ∈ c.tail i (clock D).zero, ∃ z, MemB D z x := by
  rw [c.tail_zero]
  exact c.nonempty_members i

noncomputable abbrev Segment (i k : NatIn D) :=
  BoffaF.Obstruction.Tower D c.base c.r (c.tail i) k

theorem segment (i k : NatIn D) : Nonempty (c.Segment i k) := by
  let R (m x : D) := ∃ n, MemB D n (omegaSet D) ∧
    (PA.addition D).graph i.val m n ∧ c.R n x
  have br : BDefRel (MemB D) R := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant (omegaSet D))
      (bdef_and (PA.apply3 (PA.addition D).graphBD (.constant i.val) (.var 0) (.var 2))
        (bdef_rel_apply c.bounded (.var 2) (.var 1))))
    intro _
    rfl
  apply internalTowers D c.base c.r c.V (c.tail i) R br _ _ (c.tail_step i) k
  · intro m
    let n := (PA.addition D).run i m
    exact ⟨c.v n,c.within n,n.val,mem n,((PA.addition D).graph_iff i m n).2 rfl,
      (c.graph n _).2 rfl⟩
  · rintro m x _ ⟨n,hn,add,hx⟩
    let t : NatIn D := ⟨n,(mem_omega _).1 hn⟩
    unfold tail classes
    rw [((PA.addition D).graph_iff i m t).1 add,(c.graph t _).1 hx]
    rfl

theorem segment_inhabited {i k : NatIn D} (T : c.Segment i k)
    (m : NatIn D) (hm : m ≤ k) :
    ∃ a, MemB D a T.U ∧ MemB D (ordered c.base.pair m.val a) T.d ∧
      ∃ z, MemB D z a := by
  obtain ⟨a,⟨ha,ea⟩,_⟩ := T.domain m hm
  exact ⟨a,ha,ea,T.inhabited (c.tail_nonempty i) m hm a ha ea⟩

/-- Both the agreement and the towers are conclusions. In particular, no
choice of a sequence of internal representatives is a premise. -/
theorem comparison_with_towers (G : D) (hg : c.j G = G) (n k : NatIn D) :
    ∃ i : NatIn D, Nonempty (c.Segment i ((clock D).next k)) ∧
      Nonempty (c.Segment ((clock D).next i) k) ∧
      ∀ z : NatIn D, z < n →
        (Iteration.entry c.base G (c.v i) z.val ↔
          Iteration.entry c.base G (c.v ((clock D).next i)) z.val) := by
  obtain ⟨i,hi⟩ := c.stored G hg n
  exact ⟨i,c.segment _ _,c.segment _ _,hi⟩

end BoffaF.Obstruction.Chain
