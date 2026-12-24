import BoffaF.Towers

/-!
# Comprehension, extensionality and isomorphisms of internal towers

The comparison is a table G of the model, bounded independently of the
height. At each successor we collect the relation that pairs two objects
when their members correspond under the preceding bijection.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.CoherentTagged
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open Iteration TowerConstruction

variable {D : BM} {h : BaseProperties (MemB D)} {r : D} {w : NatIn D → Set D}
  {k : NatIn D}

namespace Tower
variable (T S : Tower D h r w k)

def At (i x : D) : Prop :=
  ∃ a, MemB D a T.U ∧ entry h T.d i a ∧ MemB D x a

def Inc (i x y : D) : Prop :=
  ∃ f, MemB D f T.W ∧ entry h T.g i f ∧
    ∃ p, MemB D p T.U ∧ entry h f y p ∧ MemB D x p ∧
      ∀ z, MemB D z p → T.At i z

theorem atDef : BDefRel (MemB D) T.At := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant T.U) (bdef_and
    (entryDef h (.constant T.d) (.var 0) (.var 2)) (bdef_mem (.var 1) (.var 2))))
  intro v
  rfl

theorem incDef {n : ℕ} (i x y : Atom D n) :
    BDef (MemB D) (fun v => T.Inc (i.eval id v) (x.eval id v) (y.eval id v)) := by
  have b : BDef (MemB D) (fun v : Fin 3 → D => T.Inc (v 0) (v 1) (v 2)) := by
    apply bdef_congr (bdef_ex (.constant T.W) (bdef_and
      (entryDef h (.constant T.g) (.var 0) (.var 3))
      (bdef_ex (.constant T.U) (bdef_and (entryDef h (.var 3) (.var 2) (.var 4))
        (bdef_and (bdef_mem (.var 1) (.var 4))
          (bdef_all (.var 4) (bdef_rel_apply T.atDef (.var 0) (.var 5))))))))
    intro v
    rfl
  exact bdef_subst b ![i,x,y]

theorem at_iff (i : NatIn D) (hi : i ≤ k) {a : D} (ha : MemB D a T.U)
    (ea : entry h T.d i.val a) (x : D) : T.At i.val x ↔ MemB D x a := by
  constructor
  · rintro ⟨b, hb, eb, hx⟩
    have e := (T.domain i hi).unique ⟨hb, eb⟩ ⟨ha, ea⟩
    exact e ▸ hx
  · exact fun hx => ⟨a, ha, ea, hx⟩

theorem inside (i x : D) (hx : T.At i x) : MemB D x r := by
  obtain ⟨a, ha, _, m⟩ := hx
  exact (T.power a).1 ha x m

/-- Restriction to P(a) is essential because a coded bijection can have
extra entries outside its specified domain and codomain. -/
private theorem decode (i : NatIn D) (hi : i < k) {a b f U : D}
    (ha : MemB D a T.U) (ea : entry h T.d i.val a)
    (hb : MemB D b T.U) (eb : entry h T.d ((NatIn.clock D).next i).val b)
    (hf : MemB D f T.W) (ef : entry h T.g i.val f) (hu : IsPowerSet (MemB D) U a)
    {y p : D} (yb : MemB D y b) (hp : MemB D p U) (ep : entry h f y p)
    (x : D) : T.Inc i.val x y ↔ MemB D x p := by
  have bij := T.bijection i hi a b f ha ea hb eb hf ef U hu
  constructor
  · rintro ⟨g, hg, eg, q, _, eq, hx, qa⟩
    have e : g = f := (T.graphs i hi).unique ⟨hg, eg⟩ ⟨hf, ef⟩
    subst g
    have hq := (hu q).2 (fun t ht => (T.at_iff i hi.le ha ea t).1 (qa t ht))
    have e' : q = p := (bij.1 y yb).unique ⟨hq, eq⟩ ⟨hp, ep⟩
    exact e' ▸ hx
  · intro hx
    exact ⟨f, hf, ef, p, (T.power p).2 (fun t ht => (T.power a).1 ha t ((hu p).1 hp t ht)),
      ep, hx, fun t ht => (T.at_iff i hi.le ha ea t).2 ((hu p).1 hp t ht)⟩

theorem extensionality (i : NatIn D) (hi : i < k) {y z : D}
    (hy : T.At ((NatIn.clock D).next i).val y) (hz : T.At ((NatIn.clock D).next i).val z)
    (same : ∀ x, T.At i.val x → (T.Inc i.val x y ↔ T.Inc i.val x z)) : y = z := by
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := T.domain i hi.le
  obtain ⟨b, hb, eb, yb⟩ := hy
  have zb := (T.at_iff _ ((NatIn.next_le_iff i k).2 hi) hb eb z).1 hz
  obtain ⟨f, ⟨hf, ef⟩, _⟩ := T.graphs i hi
  obtain ⟨U, hu⟩ := h.power a
  have bij := T.bijection i hi a b f ha ea hb eb hf ef U hu
  obtain ⟨p, ⟨hp, ep⟩, _⟩ := bij.1 y yb
  obtain ⟨q, ⟨hq, eq⟩, _⟩ := bij.1 z zb
  have e : p = q := by
    apply h.ext
    intro x
    by_cases m : MemB D x a
    · exact (T.decode i hi ha ea hb eb hf ef hu yb hp ep x).symm.trans
        ((same x ((T.at_iff i hi.le ha ea x).2 m)).trans
          (T.decode i hi ha ea hb eb hf ef hu zb hq eq x))
    · exact iff_of_false (fun t => m ((hu p).1 hp x t)) (fun t => m ((hu q).1 hq x t))
  subst q
  exact (bij.2 p hp).unique ⟨yb, ep⟩ ⟨zb, eq⟩

theorem comprehension (i : NatIn D) (hi : i < k) (P : D → Prop)
    (dp : BDef (MemB D) (fun v : Fin 1 → D => P (v 0))) :
    ∃ y, T.At ((NatIn.clock D).next i).val y ∧
      ∀ x, T.At i.val x → (T.Inc i.val x y ↔ P x) := by
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := T.domain i hi.le
  obtain ⟨b, ⟨hb, eb⟩, _⟩ := T.domain _ ((NatIn.next_le_iff i k).2 hi)
  obtain ⟨f, ⟨hf, ef⟩, _⟩ := T.graphs i hi
  obtain ⟨U, hu⟩ := h.power a
  have bij := T.bijection i hi a b f ha ea hb eb hf ef U hu
  obtain ⟨p, spec⟩ := boundedCut h a P dp
  have hp := (hu p).2 (fun x hx => ((spec x).1 hx).1)
  obtain ⟨y, ⟨yb, ep⟩, _⟩ := bij.2 p hp
  refine ⟨y, ⟨b, hb, eb, yb⟩, fun x hx => ?_⟩
  rw [T.decode i hi ha ea hb eb hf ef hu yb hp ep x, spec x,
    and_iff_right ((T.at_iff i hi.le ha ea x).1 hx)]

def IsoAt (i f : D) : Prop :=
  ∃ a, MemB D a T.U ∧ entry h T.d i a ∧
    ∃ b, MemB D b S.U ∧ entry h S.d i b ∧ CodedBijection h.pair a b f

def Match (i f x y : D) : Prop :=
  ∀ u, MemB D u r → ∀ v, MemB D v r → T.At i u → S.At i v →
    entry h f u v → (T.Inc i u x ↔ S.Inc i v y)

def Preserves (i f g : D) : Prop :=
  ∀ x, MemB D x r → ∀ y, MemB D y r → entry h g x y → T.Match S i f x y

private theorem isoDef : BDefRel (MemB D) (T.IsoAt S) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant T.U)
    (bdef_and (entryDef h (.constant T.d) (.var 0) (.var 2))
      (bdef_ex (.constant S.U)
        (bdef_and (entryDef h (.constant S.d) (.var 0) (.var 3))
          (bdef_subst (bijectionDef h) ![.var 2, .var 3, .var 1])))))
  intro v
  rfl

private theorem matchDef {n : ℕ} (i f x y : Atom D n) :
    BDef (MemB D) (fun v => T.Match S (i.eval id v) (f.eval id v)
      (x.eval id v) (y.eval id v)) := by
  have b : BDef (MemB D)
      (fun v : Fin 4 → D => T.Match S (v 0) (v 1) (v 2) (v 3)) := by
    apply bdef_congr (bdef_all (.constant r) (bdef_all (.constant r)
      (bdef_imp (bdef_rel_apply T.atDef (.var 0) (.var 4))
        (bdef_imp (bdef_rel_apply S.atDef (.var 0) (.var 5))
          (bdef_imp (entryDef h (.var 1) (.var 4) (.var 5))
            (bdef_iff (T.incDef (.var 0) (.var 4) (.var 2))
              (S.incDef (.var 0) (.var 5) (.var 3))))))))
    intro v
    rfl
  exact bdef_subst b ![i,f,x,y]

private theorem presDef :
    BDef (MemB D) (fun v : Fin 3 → D => T.Preserves S (v 0) (v 1) (v 2)) := by
  apply bdef_congr (bdef_all (.constant r) (bdef_all (.constant r)
    (bdef_imp (entryDef h (.var 2) (.var 3) (.var 4))
      (T.matchDef S (.var 0) (.var 1) (.var 3) (.var 4)))))
  intro v
  rfl

private theorem lift (i : NatIn D) (hi : i < k) {f : D} (iso : T.IsoAt S i.val f) (x : D) :
    ∃! y, S.At ((NatIn.clock D).next i).val y ∧ T.Match S i.val f x y := by
  obtain ⟨a, ha, ea, b, hb, eb, bij⟩ := iso
  let P : D → Prop := fun v => ∃ u, MemB D u a ∧ entry h f u v ∧ T.Inc i.val u x
  have dp : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_ex (.constant a) (bdef_and
      (entryDef h (.constant f) (.var 1) (.var 0))
      (T.incDef (.constant i.val) (.var 1) (.constant x))))
    intro v
    rfl
  obtain ⟨y, hy, eq⟩ := S.comprehension i hi P dp
  have mt : T.Match S i.val f x y := by
    intro u _ v _ hu hv e
    have ua := (T.at_iff i hi.le ha ea u).1 hu
    have vb := (S.at_iff i hi.le hb eb v).1 hv
    rw [eq v hv]
    constructor
    · exact fun hx => ⟨u, ua, e, hx⟩
    · rintro ⟨t, ht, et, ht'⟩
      have te : t = u := (bij.2 v vb).unique ⟨ht, et⟩ ⟨ua, e⟩
      exact te ▸ ht'
  refine ⟨y, ⟨hy, mt⟩, ?_⟩
  rintro z ⟨hz, mz⟩
  apply S.extensionality i hi hz hy
  intro v hv
  obtain ⟨u, ⟨hu, e⟩, _⟩ := bij.2 v ((S.at_iff i hi.le hb eb v).1 hv)
  have m := (T.at_iff i hi.le ha ea u).2 hu
  exact (mz u (T.inside _ _ m) v (S.inside _ _ hv) m hv e).symm.trans
    (mt u (T.inside _ _ m) v (S.inside _ _ hv) m hv e)

private theorem liftBack (i : NatIn D) (hi : i < k) {f : D} (iso : T.IsoAt S i.val f) (y : D) :
    ∃! x, T.At ((NatIn.clock D).next i).val x ∧ T.Match S i.val f x y := by
  obtain ⟨g, hg⟩ := graphCode h r r (R := fun v u => entry h f u v)
    (entryDef h (.constant f) (.var 1) (.var 0))
  have inv : S.IsoAt T i.val g := by
    obtain ⟨a, ha, ea, b, hb, eb, bij⟩ := iso
    have eq (v u : D) (hv : MemB D v b) (hu : MemB D u a) :
        entry h g v u ↔ entry h f u v :=
      hg _ _ ((S.power b).1 hb v hv) ((T.power a).1 ha u hu)
    refine ⟨b, hb, eb, a, ha, ea, ?_, ?_⟩
    · intro v hv
      obtain ⟨u, ⟨hu, e⟩, un⟩ := bij.2 v hv
      exact ⟨u, ⟨hu, (eq _ _ hv hu).2 e⟩,
        fun z hz => un z ⟨hz.1, (eq _ _ hv hz.1).1 hz.2⟩⟩
    · intro u hu
      obtain ⟨v, ⟨hv, e⟩, un⟩ := bij.1 u hu
      exact ⟨v, ⟨hv, (eq _ _ hv hu).2 e⟩,
        fun z hz => un z ⟨hz.1, (eq _ _ hz.1 hu).1 hz.2⟩⟩
  have eq (x : D) : S.Match T i.val g y x ↔ T.Match S i.val f x y := by
    constructor
    · intro m u hu v hv au av e
      exact (m v hv u hu av au ((hg _ _ hv hu).2 e)).symm
    · intro m v hv u hu av au e
      exact (m u hu v hv au av ((hg _ _ hv hu).1 e)).symm
  obtain ⟨x, ⟨hx, mx⟩, un⟩ := S.lift T i hi inv y
  exact ⟨x, ⟨hx, (eq x).1 mx⟩, fun z hz => un z ⟨hz.1, (eq z).2 hz.2⟩⟩

variable {W : D}

private theorem extendIso (b : Bounds h r r W) (i : NatIn D) (hi : i < k)
    {f : D} (iso : T.IsoAt S i.val f) :
    ∃ g, MemB D g W ∧ T.IsoAt S ((NatIn.clock D).next i).val g ∧ T.Preserves S i.val f g := by
  have le := (NatIn.next_le_iff i k).2 hi
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := T.domain _ le
  obtain ⟨c, ⟨hc, ec⟩, _⟩ := S.domain _ le
  obtain ⟨g, gm, eq⟩ := b (T.Match S i.val f)
    (T.matchDef S (.constant i.val) (.constant f) (.var 0) (.var 1))
  have corr (x y : D) (hx : MemB D x a) (hy : MemB D y c) :=
    eq x y ((T.power a).1 ha x hx) ((S.power c).1 hc y hy)
  refine ⟨g, gm, ⟨a, ha, ea, c, hc, ec, ?_, ?_⟩, fun x hx y hy => (eq x y hx hy).1⟩
  · intro x hx
    obtain ⟨y, ⟨hy, mt⟩, un⟩ := T.lift S i hi iso x
    have cy := (S.at_iff _ le hc ec y).1 hy
    exact ⟨y, ⟨cy, (corr _ _ hx cy).2 mt⟩, fun z hz =>
      un z ⟨(S.at_iff _ le hc ec _).2 hz.1, (corr _ _ hx hz.1).1 hz.2⟩⟩
  · intro y hy
    obtain ⟨x, ⟨hx, mt⟩, un⟩ := T.liftBack S i hi iso y
    have ax := (T.at_iff _ le ha ea x).1 hx
    exact ⟨x, ⟨ax, (corr _ _ ax hy).2 mt⟩, fun z hz =>
      un z ⟨(T.at_iff _ le ha ea _).2 hz.1, (corr _ _ hz.1 hy).1 hz.2⟩⟩

private theorem initialIso (b : Bounds h r r W)
    (start : ∃ X, powerEdge h r (w (NatIn.clock D).zero) X) :
    ∃ f, MemB D f W ∧ T.IsoAt S (NatIn.clock D).zero.val f := by
  obtain ⟨a, ⟨ha, ea⟩, _⟩ := T.domain _ (NatIn.zero_le k)
  obtain ⟨c, ⟨hc, ec⟩, _⟩ := S.domain _ (NatIn.zero_le k)
  have ma := T.member _ (NatIn.zero_le k) a ha ea
  have mc := S.member _ (NatIn.zero_le k) c hc ec
  obtain ⟨_, _, _, _, _, _, cls, _⟩ := start
  rw [cls] at ma mc
  obtain ⟨g, bij⟩ := eqCardTrans h ma.2 (eqCardSymm h mc.2)
  obtain ⟨f, hf, eq⟩ := b (entry h g) (entryDef h (.constant g) (.var 0) (.var 1))
  have corr (x y : D) (hx : MemB D x a) (hy : MemB D y c) := eq x y (ma.1 x hx) (mc.1 y hy)
  refine ⟨f, hf, a, ha, ea, c, hc, ec, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, ⟨hy, e⟩, un⟩ := bij.1 x hx
    exact ⟨y, ⟨hy, (corr _ _ hx hy).2 e⟩,
      fun z hz => un z ⟨hz.1, (corr _ _ hx hz.1).1 hz.2⟩⟩
  · intro y hy
    obtain ⟨x, ⟨hx, e⟩, un⟩ := bij.2 y hy
    exact ⟨x, ⟨hx, (corr _ _ hx hy).2 e⟩,
      fun z hz => un z ⟨hz.1, (corr _ _ hz.1 hy).1 hz.2⟩⟩

/-- Row i of G codes a bijection, respecting the previous row if present. -/
def Row (W G i : D) : Prop :=
  ∃ f, MemB D f W ∧ Cell h W G i f ∧ T.IsoAt S i f ∧
    ∀ j, MemB D j i → Successor (MemB D) j i →
      ∀ z, MemB D z W → entry h G j z → T.Preserves S j z f

private theorem rowDef (W : D) : BDefRel (MemB D) (T.Row S W) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant W)
    (bdef_and (cellDef h W (.var 0) (.var 1) (.var 2))
      (bdef_and (bdef_rel_apply (T.isoDef S) (.var 1) (.var 2))
        (bdef_all (.var 1)
          (bdef_imp (bdef_rel_apply (NatIn.bdef_successor D) (.var 3) (.var 1))
            (bdef_all (.constant W)
              (bdef_imp (entryDef h (.var 0) (.var 3) (.var 4))
                (bdef_subst (T.presDef S) ![.var 3, .var 4, .var 2]))))))))
  intro v
  rfl

private theorem keepRow {G H : D} (n : NatIn D)
    (keep : ∀ i : NatIn D, i < n → ∀ x, Cell h W G i.val x → Cell h W H i.val x)
    (old : ∀ i : NatIn D, i < n → T.Row S W G i.val)
    (i : NatIn D) (lt : i < n) : T.Row S W H i.val := by
  obtain ⟨f, hf, cf, iso, adj⟩ := old i lt
  refine ⟨f, hf, keep i lt f cf, iso, ?_⟩
  intro j hj sj z hz ez
  let l : NatIn D := ⟨j, NatIn.below_is_number i j hj⟩
  have ln := lt_trans ((NatIn.lt_iff l i).2 hj) lt
  obtain ⟨g, _, cg, _⟩ := old l ln
  exact adj j hj sj z hz ((cg z hz).2 ((keep l ln g cg z hz).1 ez))

end Tower

/-- An internal comparison of two towers of the same height and base
class. Its graph table G supplies the map at every internal index. -/
theorem towerIso (T S : Tower D h r w k)
    (start : ∃ X, powerEdge h r (w (NatIn.clock D).zero) X) :
    ∃ W G : D, ∀ i : NatIn D, i ≤ k → T.Row S W G i.val := by
  obtain ⟨W, bound⟩ := graphCodeBound h r r
  obtain ⟨C, cb⟩ := graphCodeBound h (NatIn.omegaSet D) W
  let P : D → Prop := fun n => (MemB D n k.val ∨ n = k.val) →
    ∃ G, MemB D G C ∧ ∀ i, MemB D i (NatIn.omegaSet D) →
      MemB D i n ∨ i = n → T.Row S W G i
  have dp : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_imp
      (bdef_or (bdef_mem (.var 0) (.constant k.val)) (bdef_eq (.var 0) (.constant k.val)))
      (bdef_ex (.constant C) (bdef_all (.constant (NatIn.omegaSet D))
        (bdef_imp (bdef_or (bdef_mem (.var 2) (.var 0)) (bdef_eq (.var 2) (.var 0)))
          (bdef_rel_apply (T.rowDef S W) (.var 1) (.var 2))))))
    intro v
    rfl
  have cmp (i n : NatIn D) : (MemB D i.val n.val ∨ i.val = n.val) ↔ i ≤ n :=
    (or_congr (NatIn.lt_iff i n).symm
      ⟨fun e => Subtype.ext e, congrArg Subtype.val⟩).trans le_iff_lt_or_eq.symm
  have init : P (NatIn.clock D).zero.val := by
    intro _
    obtain ⟨f, hf, iso⟩ := T.initialIso S (W := W) bound start
    obtain ⟨G, cg, cf, _⟩ := writeCell (h := h) (U := W) (B := C) cb r (NatIn.clock D).zero f
    refine ⟨G, cg, ?_⟩
    intro i _ hi
    rcases hi with m | e
    · exact False.elim (NatIn.zero i m)
    rw [e]
    exact ⟨f, hf, cf, iso, fun j hj => (NatIn.zero j hj).elim⟩
  have step (n : NatIn D) (ih : P n.val) : P ((NatIn.clock D).next n).val := by
    intro le
    have lt := (NatIn.next_le_iff n k).1 ((cmp _ k).1 le)
    obtain ⟨G, _, rows⟩ := ih ((cmp n k).2 lt.le)
    obtain ⟨f, _, cf, iso, _⟩ := rows _ (NatIn.mem n) (.inr rfl)
    obtain ⟨g, hg, iso', link⟩ := T.extendIso S (W := W) bound n lt iso
    obtain ⟨H, ch, cg, keep⟩ :=
      writeCell (h := h) (U := W) (B := C) cb G ((NatIn.clock D).next n) g
    have old (i : NatIn D) (hi : i < (NatIn.clock D).next n) : T.Row S W G i.val :=
      rows _ (NatIn.mem i) ((cmp i n).2 ((NatIn.lt_next_iff i n).1 hi))
    refine ⟨H, ch, ?_⟩
    intro i hi cmpi
    rcases cmpi with m | e
    · let a : NatIn D := ⟨i, (NatIn.mem_omega i).1 hi⟩
      exact T.keepRow S _ keep old a ((NatIn.lt_iff a _).2 m)
    rw [e]
    refine ⟨g, hg, cg, iso', ?_⟩
    intro j hj sj z hz ez
    let l : NatIn D := ⟨j, NatIn.below_is_number _ j hj⟩
    have el := (NatIn.succ_eq (i := l) (k := (NatIn.clock D).next n)).1 sj
    have ej : j = n.val := congrArg Subtype.val (NatIn.next_injective D el)
    rw [ej] at ez ⊢
    rw [(keep n ((NatIn.clock D).advance n) f cf z hz).1 ez]
    exact link
  obtain ⟨G, _, good⟩ := NatIn.inductionOn P dp init step k (.inr rfl)
  exact ⟨W, G, fun i hi => good _ (NatIn.mem i) ((cmp i k).2 hi)⟩

end BoffaF.Obstruction
