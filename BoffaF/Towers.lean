import BoffaF.Paths

/-!
# Internally finite towers along the cardinal graph

A tower of height k is a pair of actual sets in the model. One codes
the domains, and the other codes the sequence of graphs of bijections.
Their bounds do not depend on k. The extension argument is bounded
induction on the model's own natural numbers. It uses no choice function
selecting representatives of all the cardinal classes.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.CoherentTagged
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open Iteration

structure Tower (D : BM) (h : BaseProperties (MemB D)) (r : D)
    (w : NatIn D → Set D) (k : NatIn D) where
  U : D
  W : D
  d : D
  g : D
  power : IsPowerSet (MemB D) U r
  domain : ∀ i : NatIn D, i ≤ k →
    ∃! x, MemB D x U ∧ MemB D (ordered h.pair i.val x) d
  graphs : ∀ i : NatIn D, i < k →
    ∃! f, MemB D f W ∧ MemB D (ordered h.pair i.val f) g
  member : ∀ (i : NatIn D), i ≤ k → ∀ x, MemB D x U →
    MemB D (ordered h.pair i.val x) d → x ∈ w i
  bijection : ∀ (i : NatIn D), i < k → ∀ x y f,
    MemB D x U → MemB D (ordered h.pair i.val x) d →
    MemB D y U → MemB D (ordered h.pair ((NatIn.clock D).next i).val y) d →
    MemB D f W → MemB D (ordered h.pair i.val f) g →
    ∀ p, IsPowerSet (MemB D) p x → CodedBijection h.pair y p f

namespace TowerConstruction
variable {D : BM} {h : BaseProperties (MemB D)}

def Cell (h : BaseProperties (MemB D)) (U d i x : D) : Prop :=
  ∀ y, MemB D y U → (entry h d i y ↔ y = x)

theorem cellDef (h : BaseProperties (MemB D)) (U : D) {n : ℕ}
    (d i x : Atom D n) :
    BDef (MemB D) (fun v => Cell h U (d.eval id v) (i.eval id v) (x.eval id v)) := by
  have hd : BDef (MemB D) (fun v : Fin 3 → D => Cell h U (v 0) (v 1) (v 2)) := by
    apply bdef_congr (bdef_all (.constant U)
      (bdef_iff (entryDef h (.var 0) (.var 1) (.var 3)) (bdef_eq (.var 3) (.var 2))))
    intro v
    rfl
  exact bdef_subst hd ![d,i,x]

theorem unique_iff (A : D) (F : D → Prop) :
    (∃ x, MemB D x A ∧ ∀ y, MemB D y A → (F y ↔ y = x)) ↔
    ∃! x, MemB D x A ∧ F x := by
  constructor
  · rintro ⟨x, hx, eq⟩
    exact ⟨x, ⟨hx, (eq x hx).2 rfl⟩, fun y hy => (eq y hy.1).1 hy.2⟩
  · rintro ⟨x, ⟨hx, fx⟩, u⟩
    exact ⟨x, hx, fun y hy => ⟨fun fy => u y ⟨hy, fy⟩, fun e => e.symm ▸ fx⟩⟩

theorem bijectionDef (h : BaseProperties (MemB D)) :
    BDef (MemB D) (fun v : Fin 3 → D => CodedBijection h.pair (v 0) (v 1) (v 2)) := by
  apply bdef_congr (bdef_and
    (bdef_all (.var 0) (bdef_ex (.var 1) (bdef_all (.var 1)
      (bdef_iff (entryDef h (.var 2) (.var 3) (.var 5)) (bdef_eq (.var 5) (.var 4))))))
    (bdef_all (.var 1) (bdef_ex (.var 0) (bdef_all (.var 0)
      (bdef_iff (entryDef h (.var 2) (.var 5) (.var 3)) (bdef_eq (.var 5) (.var 4)))))))
  intro v
  exact and_congr
    (forall_congr' fun x => imp_congr_right fun _ =>
      unique_iff (v 1) (fun y => entry h (v 2) x y))
    (forall_congr' fun y => imp_congr_right fun _ =>
      unique_iff (v 0) (fun x => entry h (v 2) x y))

/-- For x ⊆ r, every subset of x is an element of U = P(r). -/
def Link (h : BaseProperties (MemB D)) (U Q x y f : D) : Prop :=
  ∀ p, MemB D p Q →
    (∀ z, MemB D z U → (MemB D z p ↔ Included (MemB D) z x)) →
    CodedBijection h.pair y p f

theorem linkDef (h : BaseProperties (MemB D)) (U Q : D) :
    BDef (MemB D) (fun v : Fin 3 → D => Link h U Q (v 0) (v 1) (v 2)) := by
  apply bdef_congr (bdef_all (.constant Q)
    (bdef_imp (bdef_all (.constant U)
      (bdef_iff (bdef_mem (.var 4) (.var 3))
        (bdef_all (.var 4) (bdef_mem (.var 5) (.var 0)))))
      (bdef_subst (bijectionDef h) ![.var 1, .var 3, .var 2])))
  intro v
  rfl

theorem link_iff {U Q r x y f : D} (pU : IsPowerSet (MemB D) U r)
    (pQ : IsPowerSet (MemB D) Q U) (hx : MemB D x U) :
    Link h U Q x y f ↔
      ∀ p, IsPowerSet (MemB D) p x → CodedBijection h.pair y p f := by
  have sub := (pU x).1 hx
  have keep (z : D) (hz : Included (MemB D) z x) : MemB D z U :=
    (pU z).2 (fun a ha => sub a (hz a ha))
  constructor
  · intro t p hp
    exact t p ((pQ p).2 (fun z hz => keep z ((hp z).1 hz))) (fun z _ => hp z)
  · intro t p hp eq
    apply t p
    intro z
    exact ⟨fun hz => (eq z ((pQ p).1 hp z hz)).1 hz,
      fun hz => (eq z (keep z hz)).2 hz⟩

def Bounds (h : BaseProperties (MemB D)) (a b W : D) : Prop :=
  ∀ R : D → D → Prop, BDefRel (MemB D) R →
    ∃ f, MemB D f W ∧ ∀ i y, MemB D i a → MemB D y b → (entry h f i y ↔ R i y)

/-- Passing to a common bound forgets possible junk in the graph. -/
theorem boundedLink {r U Q W x y : D} {X Y : Set D}
    (pU : IsPowerSet (MemB D) U r) (pQ : IsPowerSet (MemB D) Q U)
    (bound : Bounds h r U W)
    (edge : powerEdge h r X Y) (hx : x ∈ X) (hy : y ∈ Y) :
    ∃ f, MemB D f W ∧ Link h U Q x y f := by
  obtain ⟨a, b, q, _, _, rfl, rfl, hq, eb⟩ := edge
  obtain ⟨p, hp⟩ := h.power x
  have yp := eqCardTrans h (eqCardTrans h hy.2 eb) (eqCardSymm h (eqCardPower h hp hq hx.2))
  obtain ⟨g, hg⟩ := yp
  obtain ⟨f, hf, agree⟩ := bound (entry h g) (entryDef h (.constant g) (.var 0) (.var 1))
  have graph (u v : D) (hu : MemB D u y) (hv : MemB D v p) :
      entry h f u v ↔ entry h g u v :=
    agree u v (hy.1 u hu) ((pU v).2 (fun z hz => hx.1 z ((hp v).1 hv z hz)))
  refine ⟨f, hf, (link_iff pU pQ ((pU x).2 hx.1)).2 ?_⟩
  intro t ht
  have eq : t = p := h.ext _ _ (fun z => (ht z).trans (hp z).symm)
  rw [eq]
  constructor
  · intro u hu
    obtain ⟨v, ⟨hv, eg⟩, un⟩ := hg.1 u hu
    exact ⟨v, ⟨hv, (graph _ _ hu hv).2 eg⟩,
      fun z hz => un z ⟨hz.1, (graph _ _ hu hz.1).1 hz.2⟩⟩
  · intro v hv
    obtain ⟨u, ⟨hu, eg⟩, un⟩ := hg.2 v hv
    exact ⟨u, ⟨hu, (graph _ _ hu hv).2 eg⟩,
      fun z hz => un z ⟨hz.1, (graph _ _ hz.1 hv).1 hz.2⟩⟩

theorem writeCell {U B : D} (b : Bounds h (NatIn.omegaSet D) U B)
    (d : D) (k : NatIn D) (z : D) :
    ∃ d', MemB D d' B ∧ Cell h U d' k.val z ∧
      ∀ (i : NatIn D), i < k → ∀ x, Cell h U d i.val x → Cell h U d' i.val x := by
  let P : D → D → Prop := fun i x =>
    (i = k.val ∧ x = z) ∨ (i ≠ k.val ∧ entry h d i x)
  have dp : BDefRel (MemB D) P := by
    unfold BDefRel
    exact bdef_or
      (bdef_and (bdef_eq (.var 0) (.constant k.val)) (bdef_eq (.var 1) (.constant z)))
      (bdef_and (bdef_not (bdef_eq (.var 0) (.constant k.val)))
        (entryDef h (.constant d) (.var 0) (.var 1)))
  obtain ⟨d', hd, eq⟩ := b P dp
  refine ⟨d', hd, ?_, ?_⟩
  · intro y hy
    rw [eq _ _ (NatIn.mem k) hy]
    simp [P]
  · intro i hi x prev y hy
    have ne : i.val ≠ k.val := fun e => (ne_of_lt hi) (Subtype.ext e)
    rw [eq _ _ (NatIn.mem i) hy]
    simpa [P, ne] using prev y hy

variable {U W Q : D} {A : D → D → Prop}

/-- Both tests mention only a bounded table, the previously represented
path and the bounded graph of the bijection. -/
def Good (h : BaseProperties (MemB D)) (U W Q : D) (A : D → D → Prop) (n d g : D) : Prop :=
  (∀ i, MemB D i (NatIn.omegaSet D) → MemB D i n ∨ i = n →
    ∃ x, MemB D x U ∧ Cell h U d i x ∧ A i x) ∧
  (∀ i, MemB D i (NatIn.omegaSet D) → MemB D i n →
    ∃ j, MemB D j (NatIn.omegaSet D) ∧ Successor (MemB D) i j ∧
    ∃ x, MemB D x U ∧ ∃ y, MemB D y U ∧ ∃ f, MemB D f W ∧
      Cell h U d i x ∧ Cell h U d j y ∧ Cell h W g i f ∧ Link h U Q x y f)

theorem goodDef (h : BaseProperties (MemB D)) (U W Q : D) (hd : BDefRel (MemB D) A) :
    BDef (MemB D) (fun v : Fin 3 → D => Good h U W Q A (v 0) (v 1) (v 2)) := by
  let O := NatIn.omegaSet D
  apply bdef_congr (bdef_and
    (bdef_all (.constant O) (bdef_imp
      (bdef_or (bdef_mem (.var 3) (.var 0)) (bdef_eq (.var 3) (.var 0)))
      (bdef_ex (.constant U) (bdef_and (cellDef h U (.var 1) (.var 3) (.var 4))
        (bdef_rel_apply hd (.var 3) (.var 4))))))
    (bdef_all (.constant O) (bdef_imp (bdef_mem (.var 3) (.var 0))
      (bdef_ex (.constant O) (bdef_and
        (bdef_rel_apply (NatIn.bdef_successor D) (.var 3) (.var 4))
        (bdef_ex (.constant U) (bdef_ex (.constant U) (bdef_ex (.constant W)
          (bdef_and (cellDef h U (.var 1) (.var 3) (.var 5))
            (bdef_and (cellDef h U (.var 1) (.var 4) (.var 6))
              (bdef_and (cellDef h W (.var 2) (.var 3) (.var 7))
                (bdef_subst (linkDef h U Q) ![.var 5, .var 6, .var 7]))))))))))))
  intro v
  rfl

theorem good_iff (n : NatIn D) (d g : D) :
    Good h U W Q A n.val d g ↔
    (∀ i : NatIn D, i ≤ n → ∃ x, MemB D x U ∧ Cell h U d i.val x ∧ A i.val x) ∧
    (∀ i : NatIn D, i < n →
      ∃ x, MemB D x U ∧ ∃ y, MemB D y U ∧ ∃ f, MemB D f W ∧
        Cell h U d i.val x ∧ Cell h U d ((NatIn.clock D).next i).val y ∧
          Cell h W g i.val f ∧ Link h U Q x y f) := by
  constructor
  · rintro ⟨dom, adj⟩
    constructor
    · intro i hi
      apply dom _ (NatIn.mem i)
      exact (lt_or_eq_of_le hi).imp (NatIn.lt_iff i n).mp (congrArg Subtype.val)
    · intro i hi
      obtain ⟨j, hj, sj, witnesses⟩ := adj _ (NatIn.mem i) ((NatIn.lt_iff i n).1 hi)
      let k : NatIn D := ⟨j, (NatIn.mem_omega j).1 hj⟩
      have e := (NatIn.succ_eq (i := i) (k := k)).mp sj
      rw [e]
      exact witnesses
  · rintro ⟨dom, adj⟩
    constructor
    · intro i hi cmp
      let l : NatIn D := ⟨i, (NatIn.mem_omega i).1 hi⟩
      apply dom l
      exact cmp.elim (fun lt => le_of_lt ((NatIn.lt_iff l n).2 lt))
        (fun eq => le_of_eq (Subtype.ext eq))
    · intro i hi lt
      let l : NatIn D := ⟨i, (NatIn.mem_omega i).1 hi⟩
      exact ⟨_, NatIn.mem ((NatIn.clock D).next l), NatIn.successor l,
        adj l ((NatIn.lt_iff l n).2 lt)⟩

/-- This is the only induction in the construction of a whole tower.
At a successor we use just the two old tables, one new domain, and
one new graph. Only their values on earlier indices must be retained. -/
theorem fragments (h : BaseProperties (MemB D)) (U W Q : D)
    (hd : BDefRel (MemB D) A)
    (start : ∃ x, MemB D x U ∧ A (NatIn.clock D).zero.val x)
    (advance : ∀ (i : NatIn D) x, MemB D x U → A i.val x →
      ∃ y, MemB D y U ∧ A ((NatIn.clock D).next i).val y ∧
        ∃ f, MemB D f W ∧ Link h U Q x y f)
    (k : NatIn D) : ∃ d g, Good h U W Q A k.val d g := by
  obtain ⟨B, db⟩ := graphCodeBound h (NatIn.omegaSet D) U
  obtain ⟨C, gc⟩ := graphCodeBound h (NatIn.omegaSet D) W
  let P : D → Prop := fun n =>
    ∃ d, MemB D d B ∧ ∃ g, MemB D g C ∧ Good h U W Q A n d g
  have dp : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_ex (.constant B) (bdef_ex (.constant C) (goodDef h U W Q hd)))
    intro v
    rfl
  have base : P (NatIn.clock D).zero.val := by
    obtain ⟨x, hx, ax⟩ := start
    obtain ⟨d, dm, dx, _⟩ := writeCell (h := h) (U := U) (B := B) db U (NatIn.clock D).zero x
    obtain ⟨g, gm, _⟩ := gc (fun a _ => a = a) (bdef_eq (.var 0) (.var 0))
    refine ⟨d, dm, g, gm, (good_iff _ d g).2 ⟨?_, ?_⟩⟩
    · intro i hi
      rw [le_antisymm hi (NatIn.zero_le i)]
      exact ⟨x, hx, dx, ax⟩
    · intro i hi
      exact False.elim (not_lt_of_ge (NatIn.zero_le i) hi)
  have step (n : NatIn D) (old : P n.val) : P ((NatIn.clock D).next n).val := by
    obtain ⟨d, _, g, _, ok⟩ := old
    obtain ⟨dom, adj⟩ := (good_iff n d g).1 ok
    obtain ⟨x, hx, dx, ax⟩ := dom n le_rfl
    obtain ⟨y, hy, ay, f, hf, link⟩ := advance n x hx ax
    obtain ⟨d', dm, dy, keep⟩ := writeCell (h := h) (U := U) (B := B)
      db d ((NatIn.clock D).next n) y
    obtain ⟨g', gm, gf, save⟩ := writeCell (h := h) (U := W) (B := C) gc g n f
    refine ⟨d', dm, g', gm, (good_iff _ d' g').2 ⟨?_, ?_⟩⟩
    · intro i hi
      rcases lt_or_eq_of_le hi with lt | e
      · obtain ⟨z, hz, dz, az⟩ := dom i ((NatIn.lt_next_iff i n).1 lt)
        exact ⟨z, hz, keep i lt z dz, az⟩
      · rw [e]
        exact ⟨y, hy, dy, ay⟩
    · intro i hi
      rcases lt_or_eq_of_le ((NatIn.lt_next_iff i n).1 hi) with lt | e
      · obtain ⟨a, ha, b, hb, c, hc, da, dc, gg, ls⟩ := adj i lt
        have lt' := (NatIn.lt_next_iff ((NatIn.clock D).next i) n).2
          ((NatIn.next_le_iff i n).2 lt)
        exact ⟨a, ha, b, hb, c, hc, keep i hi a da, keep _ lt' b dc, save i lt c gg, ls⟩
      · subst i
        exact ⟨x, hx, y, hy, f, hf, keep n hi x dx, dy, gf, link⟩
  obtain ⟨d, _, g, _, ok⟩ := NatIn.inductionOn P dp base step k
  exact ⟨d, g, ok⟩

end TowerConstruction

open TowerConstruction in
/-- Towers exist for every internal height along a bounded-definable path
of the power graph. The hypotheses on the path are pointwise and do not
include any coherent choice of representatives or of bijections. -/
theorem internalTowers (D : BM) (h : BaseProperties (MemB D)) (r V : D)
    (w : NatIn D → Set D) (R : D → D → Prop) (bd : BDefRel (MemB D) R)
    (codes : ∀ i : NatIn D, ∃ x, MemB D x V ∧ R i.val x)
    (exactClass : ∀ (i : NatIn D) x, MemB D x V → R i.val x → w i = {z | MemB D z x})
    (edge : ∀ i, powerEdge h r (w i) (w ((NatIn.clock D).next i)))
    (k : NatIn D) : Nonempty (Tower D h r w k) := by
  obtain ⟨U, pU⟩ := h.power r
  obtain ⟨Q, pQ⟩ := h.power U
  obtain ⟨W, wb⟩ := graphCodeBound h r U
  let A : D → D → Prop := fun i x => ∃ c, MemB D c V ∧ R i c ∧ MemB D x c
  have da : BDefRel (MemB D) A := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant V) (bdef_and
      (bdef_rel_apply bd (.var 0) (.var 2)) (bdef_mem (.var 1) (.var 2))))
    intro v
    rfl
  have spec (i : NatIn D) (x : D) : A i.val x ↔ x ∈ w i := by
    constructor
    · rintro ⟨c, hc, rc, m⟩
      rw [exactClass i c hc rc]
      exact m
    · intro hx
      obtain ⟨c, hc, rc⟩ := codes i
      rw [exactClass i c hc rc] at hx
      exact ⟨c, hc, rc, hx⟩
  have level (i : NatIn D) : ∃ x, MemB D x U ∧ A i.val x := by
    obtain ⟨x, _, _, hx, _, eq, _⟩ := edge i
    refine ⟨x, (pU x).2 hx, (spec i x).2 ?_⟩
    rw [eq]
    exact ⟨hx, eqCardSelf h x⟩
  have advance (i : NatIn D) (x : D) (_ : MemB D x U) (ax : A i.val x) :
      ∃ y, MemB D y U ∧ A ((NatIn.clock D).next i).val y ∧
        ∃ f, MemB D f W ∧ Link h U Q x y f := by
    obtain ⟨y, hy, ay⟩ := level ((NatIn.clock D).next i)
    exact ⟨y, hy, ay, boundedLink pU pQ wb (edge i) ((spec i x).1 ax) ((spec _ y).1 ay)⟩
  obtain ⟨d, g, ok⟩ := fragments h U W Q da (level _) advance k
  obtain ⟨dom, adj⟩ := (good_iff k d g).1 ok
  refine ⟨⟨U, W, d, g, pU, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    obtain ⟨x, hx, dx, _⟩ := dom i hi
    exact (unique_iff U (entry h d i.val)).1 ⟨x, hx, dx⟩
  · intro i hi
    obtain ⟨_, _, _, _, f, hf, _, _, gf, _⟩ := adj i hi
    exact (unique_iff W (entry h g i.val)).1 ⟨f, hf, gf⟩
  · intro i hi x hx ex
    obtain ⟨z, _, dz, az⟩ := dom i hi
    rw [(dz x hx).1 ex]
    exact (spec i z).1 az
  · intro i hi x y f hx ex hy ey hf ef
    obtain ⟨a, ha, b, _, c, _, da', db', gc, link⟩ := adj i hi
    rw [(da' x hx).1 ex, (db' y hy).1 ey, (gc f hf).1 ef]
    exact (link_iff pU pQ ha).1 link

theorem Tower.inhabited {D : BM} {h : BaseProperties (MemB D)} {r : D}
    {w : NatIn D → Set D} {k : NatIn D} (T : Tower D h r w k)
    (h0 : ∀ x ∈ w (NatIn.clock D).zero, ∃ z, MemB D z x)
    (i : NatIn D) (hi : i ≤ k) (x : D) (hx : MemB D x T.U)
    (e : MemB D (ordered h.pair i.val x) T.d) : ∃ z, MemB D z x := by
  by_cases iz : i = (NatIn.clock D).zero
  · exact h0 _ (iz ▸ T.member i hi x hx e)
  obtain ⟨j, rfl⟩ := (NatIn.clock D).pred i iz
  have hj : j < k := (NatIn.next_le_iff j k).1 hi
  obtain ⟨u, ⟨hu, du⟩, _⟩ := T.domain j (le_of_lt hj)
  obtain ⟨f, ⟨hf, gf⟩, _⟩ := T.graphs j hj
  obtain ⟨p, hp⟩ := h.power u
  have bij := T.bijection j hj u x f hu du hx e hf gf p hp
  obtain ⟨a, empty⟩ := h.empty
  have mem : MemB D a p := (hp a).2 (fun z hz => (empty z hz).elim)
  obtain ⟨z, ⟨hz, _⟩, _⟩ := bij.2 a mem
  exact ⟨z, hz⟩

end BoffaF.Obstruction
