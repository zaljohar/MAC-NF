import BoffaF.Naturals

/-!
# Stabilization of internally finite prefixes

A trace is a bounded binary relation on the model's own natural numbers.
The shift sends row i to row 1+j(i), and column k to column j(k). We do
not assume that a column or a row is pointwise fixed.

First the direction of lexicographic comparison of adjacent rows is
constant. The proof uses the parity of the first exceptional index. In
either direction the first k bits eventually stabilize, by induction in
the model on k. Thus there is no conversion of truth vectors to binary
numerals and no appeal to external finiteness of their lengths.
-/

namespace BoffaF.Obstruction.Trace

open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa
open NatIn

variable {D : BM}

private theorem invariant_empty (J : ClockShift (clock D)) (P : D → Prop)
    (dP : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)))
    (hz : ¬ P (clock D).zero.val)
    (inv : ∀ i : NatIn D, P ((clock D).next (J.act i)).val ↔ P i.val) :
    ∀ i : NatIn D, ¬ P i.val := by
  intro i hi
  obtain ⟨n,hn,hmin⟩ := minimum P dP ⟨i,hi⟩
  have ne : n ≠ (clock D).zero := by
    intro eq
    rw [eq] at hn
    exact hz hn
  obtain ⟨m,hm⟩ := (clock D).pred n ne
  obtain ⟨u,hu⟩ := J.onto m
  have hu' := (congrArg (clock D).next hu).trans hm
  have pu : P u.val := (inv u).1 (by rw [hu']; exact hn)
  have e : (clock D).next (J.act n) = n :=
    le_antisymm (((clock D).mono (J.mono (hmin u pu))).trans (le_of_eq hu'))
      (hmin _ ((inv n).2 hn))
  exact (clock D).flip (J.act n) ((congrArg (clock D).parity e).trans (J.parity n).symm)

theorem invariant_constant (J : ClockShift (clock D)) (P : D → Prop)
    (dP : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)))
    (inv : ∀ i : NatIn D, P ((clock D).next (J.act i)).val ↔ P i.val) :
    (∀ i : NatIn D, P i.val) ∨ (∀ i : NatIn D, ¬ P i.val) := by
  classical
  by_cases h : P (clock D).zero.val
  · have r := invariant_empty J (fun x => ¬ P x) (bdef_not dP) (not_not.mpr h)
      (fun i => not_congr (inv i))
    exact .inl (fun i => not_not.mp (r i))
  · exact .inr (invariant_empty J P dP h inv)

variable (A : D → D → Prop)

/-- The lexicographic comparison uses 0 < 1 and reads the low indices first. -/
def rises (i : NatIn D) : Prop :=
  ∃ k : NatIn D, ¬ A i.val k.val ∧ A ((clock D).next i).val k.val ∧
    ∀ z : NatIn D, z < k → (A i.val z.val ↔ A ((clock D).next i).val z.val)

private def upAt (x : D) : Prop :=
  ∃ y, MemB D y (omegaSet D) ∧ Successor (MemB D) x y ∧
  ∃ k, MemB D k (omegaSet D) ∧ ¬ A x k ∧ A y k ∧
    ∀ z, MemB D z k → (A x z ↔ A y z)

private theorem upDef (dA : BDefRel (MemB D) A) :
    BDef (MemB D) (fun v : Fin 1 → D => upAt A (v 0)) := by
  have prefixDef := bdef_all (E := MemB D) (n := 3) (.var 2)
    (bdef_iff (bdef_rel_apply dA (.var 0) (.var 3))
      (bdef_rel_apply dA (.var 1) (.var 3)))
  have witness := bdef_ex (E := MemB D) (n := 2) (.constant (omegaSet D))
    (bdef_and (bdef_not (bdef_rel_apply dA (.var 0) (.var 2)))
      (bdef_and (bdef_rel_apply dA (.var 1) (.var 2)) prefixDef))
  apply bdef_congr (bdef_ex (.constant (omegaSet D))
    (bdef_and (bdef_rel_apply (bdef_successor D) (.var 0) (.var 1)) witness))
  intro _
  rfl

private theorem upMeaning (i : NatIn D) : upAt A i.val ↔ rises A i := by
  constructor
  · rintro ⟨y,_,hy,k,hk,h0,h1,eq⟩
    obtain ⟨h,_⟩ := model_shift D
    have e : y = ((clock D).next i).val :=
      h.ext _ _ (fun z => (hy z).trans (successor i z).symm)
    subst y
    exact ⟨⟨k,(mem_omega k).1 hk⟩,h0,h1,fun z hz => eq z.val hz⟩
  · rintro ⟨k,h0,h1,eq⟩
    exact ⟨_,mem _,successor i,_,mem k,h0,h1,
      fun z hz => eq ⟨z,below_is_number k z hz⟩ hz⟩

/-- Equivariance is a hypothesis on the external comparison of rows.
It is never used as a formula of Separation. -/
def Equivariant (J : ClockShift (clock D)) : Prop :=
  ∀ i k : NatIn D, A ((clock D).next (J.act i)).val (J.act k).val ↔ A i.val k.val

private theorem rises_move (J : ClockShift (clock D)) (ha : Equivariant A J)
    (i : NatIn D) : rises A ((clock D).next (J.act i)) ↔ rises A i := by
  have second (k : NatIn D) :
      A ((clock D).next ((clock D).next (J.act i))).val (J.act k).val ↔
        A ((clock D).next i).val k.val := by
    rw [← J.next]
    exact ha _ _
  constructor
  · rintro ⟨k,h0,h1,eq⟩
    obtain ⟨u,rfl⟩ := J.onto k
    exact ⟨u,(not_congr (ha i u)).1 h0,(second u).1 h1,fun z hz =>
      (ha i z).symm.trans ((eq (J.act z) ((J.lt z u).2 hz)).trans (second z))⟩
  · rintro ⟨k,h0,h1,eq⟩
    refine ⟨J.act k,(not_congr (ha i k)).2 h0,(second k).2 h1,?_⟩
    intro z hz
    obtain ⟨u,rfl⟩ := J.onto z
    exact (ha i u).trans ((eq u ((J.lt u k).1 hz)).trans (second u).symm)

/-- Once all earlier bits are unchanged, this bit can only increase. -/
def OneWay : Prop :=
  ∀ i k : NatIn D,
    (∀ z : NatIn D, z < k → (A i.val z.val ↔ A ((clock D).next i).val z.val)) →
    A i.val k.val → A ((clock D).next i).val k.val

private theorem direction (dA : BDefRel (MemB D) A) (J : ClockShift (clock D))
    (ha : Equivariant A J) : OneWay A ∨ OneWay (fun x y => ¬ A x y) := by
  have inv (i : NatIn D) : upAt A ((clock D).next (J.act i)).val ↔ upAt A i.val :=
    (upMeaning A _).trans ((rises_move A J ha i).trans (upMeaning A _).symm)
  rcases invariant_constant J _ (upDef A dA) inv with inc | dec
  · left
    intro i k eq hi
    obtain ⟨l,hl,hl',before⟩ := (upMeaning A i).1 (inc i)
    rcases lt_trichotomy l k with h | e | h
    · exact (hl ((eq _ h).2 hl')).elim
    · subst l
      exact hl'
    · exact (before k h).1 hi
  · right
    intro i k eq hi hn
    apply dec i
    apply (upMeaning A i).2
    refine ⟨k,hi,hn,?_⟩
    intro z hz
    exact not_iff_not.mp (eq z hz)

/-- Eventually every row agrees with a designated row on the initial
segment. All quantifiers used to define this property are bounded. -/
def Settles (k : NatIn D) : Prop :=
  ∃ t : NatIn D, ∀ i : NatIn D, t ≤ i →
    ∀ z : NatIn D, z < k → (A i.val z.val ↔ A t.val z.val)

private def settledAt (k : D) : Prop :=
  ∃ t, MemB D t (omegaSet D) ∧ ∀ i, MemB D i (omegaSet D) → ¬ MemB D i t →
    ∀ z, MemB D z k → (A i z ↔ A t z)

private theorem settledDef (dA : BDefRel (MemB D) A) :
    BDef (MemB D) (fun v : Fin 1 → D => settledAt A (v 0)) := by
  have pre := bdef_all (E := MemB D) (n := 3) (.var 0)
    (bdef_iff (bdef_rel_apply dA (.var 2) (.var 3))
      (bdef_rel_apply dA (.var 1) (.var 3)))
  apply bdef_congr (bdef_ex (.constant (omegaSet D)) (bdef_all (.constant (omegaSet D))
    (bdef_imp (bdef_not (bdef_mem (.var 2) (.var 1))) pre)))
  intro _
  rfl

private theorem settledMeaning (k : NatIn D) : settledAt A k.val ↔ Settles A k := by
  constructor
  · rintro ⟨t,ht,h⟩
    exact ⟨⟨t,(mem_omega _).1 ht⟩, fun i hi z hz => h i.val (mem i)
      (not_lt_of_ge hi) z.val hz⟩
  · rintro ⟨t,h⟩
    exact ⟨t.val,mem t,fun i hi hle z hz =>
      h ⟨i,(mem_omega _).1 hi⟩ (le_of_not_gt hle) ⟨z,below_is_number k z hz⟩ hz⟩

private theorem propagate (dA : BDefRel (MemB D) A) (u k : NatIn D)
    (hu : A u.val k.val)
    (step : ∀ i : NatIn D, u ≤ i → A i.val k.val → A ((clock D).next i).val k.val) :
    ∀ i : NatIn D, u ≤ i → A i.val k.val := by
  intro i hi
  by_contra hn
  let P (x : D) := ¬ MemB D x u.val ∧ ¬ A x k.val
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) :=
    bdef_and (bdef_not (bdef_mem (.var 0) (.constant u.val)))
      (bdef_not (bdef_rel_apply dA (.var 0) (.constant k.val)))
  obtain ⟨n,⟨hle,hbad⟩,hm⟩ := minimum P hd ⟨i,not_lt_of_ge hi,hn⟩
  have ult : u < n := lt_of_le_of_ne (le_of_not_gt hle) (by
    intro e
    subst n
    exact hbad hu)
  have nz : n ≠ (clock D).zero := by
    intro e
    rw [e] at ult
    exact zero u.val ult
  obtain ⟨m,rfl⟩ := (clock D).pred n nz
  have um : u ≤ m := by
    rcases (successor m u.val).1 ult with h | h
    · exact le_of_lt ((lt_iff u m).2 h)
    · exact le_of_eq (Subtype.ext h)
  apply hbad
  apply step m um
  by_contra h
  exact not_le_of_gt ((clock D).advance m) (hm m ⟨not_lt_of_ge um,h⟩)

private theorem step_settles (dA : BDefRel (MemB D) A) (mono : OneWay A)
    (k : NatIn D) (hk : Settles A k) : Settles A ((clock D).next k) := by
  classical
  obtain ⟨t,ht⟩ := hk
  have old (u i : NatIn D) (tu : t ≤ u) (ui : u ≤ i) (z : NatIn D) (hz : z < k) :
      A i.val z.val ↔ A u.val z.val :=
    (ht i (tu.trans ui) z hz).trans (ht u tu z hz).symm
  have expandStep : ∃ u : NatIn D, t ≤ u ∧
      ∀ i : NatIn D, u ≤ i → (A i.val k.val ↔ A u.val k.val) := by
    by_cases ex : ∃ u : NatIn D, t ≤ u ∧ A u.val k.val
    · obtain ⟨u,tu,hu⟩ := ex
      refine ⟨u,tu,fun i ui => iff_of_true ?_ hu⟩
      refine propagate A dA u k hu ?_ i ui
      intro m um
      exact mono m k (fun z hz =>
        (old m _ (tu.trans um) (le_of_lt ((clock D).advance m)) z hz).symm)
    · exact ⟨t,le_rfl,fun i ti => iff_of_false
        (fun hi => ex ⟨i,ti,hi⟩) (fun ht' => ex ⟨t,le_rfl,ht'⟩)⟩
  obtain ⟨u,tu,hu⟩ := expandStep
  refine ⟨u,?_⟩
  intro i ui z hz
  rcases (successor k z.val).1 hz with h | h
  · exact old u i tu ui z h
  · have e : z = k := Subtype.ext h
    rw [e]
    exact hu i ui

private theorem settles_mono (dA : BDefRel (MemB D) A) (mono : OneWay A)
    (k : NatIn D) : Settles A k := by
  apply (settledMeaning A k).1
  refine inductionOn (settledAt A) (settledDef A dA) ?_ ?_ k
  · apply (settledMeaning A (clock D).zero).2
    exact ⟨(clock D).zero,fun _ _ z hz => (zero z.val hz).elim⟩
  · intro i hi
    exact (settledMeaning A _).2
      (step_settles A dA mono i ((settledMeaning A _).1 hi))

/-- No pointwise fixedness of k is needed. -/
theorem stabilization (dA : BDefRel (MemB D) A) (J : ClockShift (clock D))
    (ha : Equivariant A J) (k : NatIn D) : Settles A k := by
  rcases direction A dA J ha with mon | mon
  · exact settles_mono A dA mon k
  · obtain ⟨t,ht⟩ := settles_mono (fun x y => ¬ A x y) (bdef_not dA) mon k
    exact ⟨t,fun i hi z hz => not_iff_not.mp (ht i hi z hz)⟩

theorem adjacent (dA : BDefRel (MemB D) A) (J : ClockShift (clock D))
    (ha : Equivariant A J) (k : NatIn D) :
    ∃ i : NatIn D, ∀ z : NatIn D, z < k →
      (A i.val z.val ↔ A ((clock D).next i).val z.val) := by
  obtain ⟨i,hi⟩ := stabilization A dA J ha k
  exact ⟨i,fun z hz => (hi _ (le_of_lt ((clock D).advance i)) z hz).symm⟩

end BoffaF.Obstruction.Trace
