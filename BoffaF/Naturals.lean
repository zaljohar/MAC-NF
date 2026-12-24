import BoffaF.Arithmetic
import Mathlib.Order.RelClasses

/-!
# The natural numbers of each model of Boffa–MacLane

The index order is membership on the entire internal omega. The proof uses
bounded Separation with parameters in the pure language. In particular,
the induction and minimum rules below require bounded definitions. There
is no external well-foundedness assertion for the resulting linear order.

Parity is constructed by intersecting the internal sets containing zero and
closed under double successor. An automorphism acts on this intersection
via its action on internal sets, with no Separation involving the automorphism.
-/

namespace BoffaF.Obstruction.NatIn
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.CoherentTagged StrictHomogeneity.DefinableMaps
open StrictHomogeneity.BoundedBoffa

noncomputable section

variable {D : BM}

private theorem props (D : BM) : BaseProperties (MemB D) := by
  obtain ⟨h, _⟩ := model_shift D
  exact h

private theorem empty_unique {x y : D}
    (a : ∀ z, ¬ MemB D z x) (b : ∀ z, ¬ MemB D z y) : x = y :=
  (props D).ext x y (fun z => iff_of_false (a z) (b z))

private theorem succ_unique {x y z : D}
    (a : Successor (MemB D) x y) (b : Successor (MemB D) x z) : y = z :=
  (props D).ext y z (fun w => (a w).trans (b w).symm)

/-- The unbounded presentation of successor is equivalent to a bounded one. -/
theorem bdef_successor (D : BM) : BDefRel (MemB D) (Successor (MemB D)) := by
  unfold BDefRel
  apply bdef_congr (bdef_and (bdef_mem (.var 0) (.var 1))
    (bdef_and (bdef_all (.var 0) (bdef_mem (.var 2) (.var 1)))
      (bdef_all (.var 1) (bdef_or (bdef_mem (.var 2) (.var 0))
        (bdef_eq (.var 2) (.var 0))))))
  intro v
  change (MemB D (v 0) (v 1) ∧ (∀ z, MemB D z (v 0) → MemB D z (v 1)) ∧
      (∀ z, MemB D z (v 1) → MemB D z (v 0) ∨ z = v 0)) ↔
    Successor (MemB D) (v 0) (v 1)
  constructor
  · rintro ⟨hx, hi, ho⟩ z
    exact ⟨ho z, fun hz => hz.elim (hi z) (fun e => e.symm ▸ hx)⟩
  · intro h
    exact ⟨(h _).2 (.inr rfl), fun z hz => (h z).2 (.inl hz), fun z => (h z).1⟩

private def origin (D : BM) : NatIn D :=
  let e := Classical.choose (props D).empty
  ⟨e, (number_meaning D e).2 (by
    rintro A ⟨⟨z, hz, hA⟩, _⟩
    have eq : e = z := empty_unique (Classical.choose_spec (props D).empty) hz
    exact eq.symm ▸ hA)⟩

private theorem empty_origin (z : D) : ¬ MemB D z (origin D).val :=
  Classical.choose_spec (props D).empty z

private def up (i : NatIn D) : NatIn D :=
  let h := successors_exist (props D).pair (props D).union i.val
  let y := Classical.choose h
  ⟨y, (number_meaning D y).2 (by
    intro A hA
    obtain ⟨z, hz, hs⟩ := hA.2 i.val ((number_meaning D i.val).1 i.property A hA)
    have eq : y = z := succ_unique (Classical.choose_spec h) hs
    exact eq.symm ▸ hz)⟩

private theorem up_spec (i : NatIn D) : Successor (MemB D) i.val (up i).val :=
  Classical.choose_spec (successors_exist (props D).pair (props D).union i.val)

private theorem bounded_inductive (D : BM) :
    BDef (MemB D) (fun v : Fin 1 → D => InductiveSet D (v 0)) := by
  apply bdef_congr (bdef_and (bdef_mem (.constant (origin D).val) (.var 0))
    (bdef_all (.var 0) (bdef_ex (.var 0)
      (bdef_rel_apply (bdef_successor D) (.var 1) (.var 2)))))
  intro v
  change (MemB D (origin D).val (v 0) ∧
    (∀ x, MemB D x (v 0) → ∃ y, MemB D y (v 0) ∧ Successor (MemB D) x y)) ↔ _
  constructor
  · rintro ⟨hz, hs⟩
    exact ⟨⟨_, empty_origin, hz⟩, hs⟩
  · rintro ⟨⟨e, he, hz⟩, hs⟩
    exact ⟨(empty_unique he empty_origin) ▸ hz, hs⟩

/-- Intersect the inductive subsets of one fixed inductive set. Any
other inductive set can itself be intersected with the fixed set. -/
private theorem omega_exists (D : BM) :
    ∃ W : D, ∀ x, MemB D x W ↔ holdsAt D numberFormula x := by
  obtain ⟨I, hI⟩ := (props D).infinity
  change InductiveSet D I at hI
  obtain ⟨P, hP⟩ := (props D).power I
  let Q : D → Prop := fun x => ∀ a, MemB D a P → InductiveSet D a → MemB D x a
  have hd : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) := by
    apply bdef_congr (bdef_all (.constant P)
      (bdef_imp (bdef_subst (bounded_inductive D) ![.var 1])
        (bdef_mem (.var 0) (.var 1))))
    intro v
    rfl
  obtain ⟨W, hW⟩ := boundedCut (props D) I Q hd
  refine ⟨W, fun x => ?_⟩
  rw [hW, number_meaning]
  constructor
  · rintro ⟨_, hx⟩ A hA
    obtain ⟨J, hJ⟩ := boundedCut (props D) I (fun u => MemB D u A)
      (bdef_mem (.var 0) (.constant A))
    have hJP := (hP J).2 (fun u hu => ((hJ u).1 hu).1)
    have hJI : InductiveSet D J := by
      constructor
      · have hz := (number_meaning D _).1 (origin D).property
        exact ⟨_, empty_origin, (hJ _).2 ⟨hz I hI, hz A hA⟩⟩
      · intro u hu
        obtain ⟨ui, ua⟩ := (hJ u).1 hu
        obtain ⟨y, hy, sy⟩ := hI.2 u ui
        obtain ⟨z, hz, sz⟩ := hA.2 u ua
        exact ⟨y, (hJ y).2 ⟨hy, (succ_unique sz sy) ▸ hz⟩, sy⟩
    exact ((hJ x).1 (hx J hJP hJI)).2
  · intro hx
    exact ⟨hx I hI, fun a _ => hx a⟩

def omegaSet (D : BM) : D := Classical.choose (omega_exists D)

theorem mem_omega (x : D) : MemB D x (omegaSet D) ↔ holdsAt D numberFormula x :=
  Classical.choose_spec (omega_exists D) x

theorem mem (i : NatIn D) : MemB D i.val (omegaSet D) :=
  (mem_omega _).2 i.property

private theorem induct (P : D → Prop)
    (hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0))) (base : P (origin D).val)
    (step : ∀ i : NatIn D, P i.val → P (up i).val) (i : NatIn D) : P i.val := by
  obtain ⟨A, hA⟩ := boundedCut (props D) (omegaSet D) P hd
  have h : InductiveSet D A := by
    refine ⟨⟨_, empty_origin, (hA _).2 ⟨mem (origin D), base⟩⟩, ?_⟩
    intro x hx
    obtain ⟨hxW, hp⟩ := (hA x).1 hx
    let k : NatIn D := ⟨x, (mem_omega x).1 hxW⟩
    exact ⟨_, (hA _).2 ⟨mem (up k), step k hp⟩, up_spec k⟩
  exact ((hA i.val).1 ((number_meaning D _).1 i.property A h)).2

private theorem pred_exists (i : NatIn D) (hi : i ≠ origin D) :
    ∃ k, up k = i := by
  let P : D → Prop := fun x => x = (origin D).val ∨
    ∃ y, MemB D y (omegaSet D) ∧ Successor (MemB D) y x
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_or (bdef_eq (.var 0) (.constant (origin D).val))
      (bdef_ex (.constant (omegaSet D)) (bdef_rel_apply (bdef_successor D) (.var 1) (.var 0))))
    intro v
    rfl
  rcases induct P hd (.inl rfl) (fun k _ => .inr ⟨_, mem k, up_spec k⟩) i with h | ⟨y, hy, h⟩
  · exact False.elim (hi (Subtype.ext h))
  · let k : NatIn D := ⟨y, (mem_omega y).1 hy⟩
    exact ⟨k, Subtype.ext (succ_unique (up_spec k) h)⟩

/-! ## Linear order and discreteness -/

theorem below_is_number (i : NatIn D) (x : D) (hx : MemB D x i.val) :
    holdsAt D numberFormula x := by
  let P : D → Prop := fun y => ∀ z, MemB D z y → MemB D z (omegaSet D)
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_all (.var 0) (bdef_mem (.var 1) (.constant (omegaSet D))))
    intro v
    rfl
  have hs : ∀ k : NatIn D, P k.val → P (up k).val := by
    intro k hk z hz
    rcases (up_spec k z).1 hz with h | rfl
    · exact hk z h
    · exact mem k
  exact (mem_omega x).1 (induct P hd (fun z hz => (empty_origin z hz).elim) hs i x hx)

private theorem mem_transitive (k : NatIn D) :
    ∀ y, MemB D y k.val → ∀ x, MemB D x y → MemB D x k.val := by
  let P : D → Prop := fun z => ∀ y, MemB D y z → ∀ x, MemB D x y → MemB D x z
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_all (.var 0)
      (bdef_all (.var 1) (bdef_mem (.var 2) (.var 0))))
    intro v
    rfl
  refine induct P hd (fun y hy => (empty_origin y hy).elim) ?_ k
  intro i ih y hy x hx
  apply (up_spec i x).2
  left
  rcases (up_spec i y).1 hy with h | rfl
  · exact ih y h x hx
  · exact hx

private theorem up_below (i k : NatIn D) :
    MemB D i.val k.val → MemB D (up i).val k.val ∨ (up i).val = k.val := by
  let P : D → Prop := fun z =>
    MemB D i.val z → MemB D (up i).val z ∨ (up i).val = z
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) :=
    bdef_imp (bdef_mem (.constant i.val) (.var 0))
      (bdef_or (bdef_mem (.constant (up i).val) (.var 0)) (bdef_eq (.constant (up i).val) (.var 0)))
  refine induct P hd (fun h => (empty_origin _ h).elim) ?_ k
  intro m ih hm
  rcases (up_spec m i.val).1 hm with h | h
  · exact .inl ((up_spec m _).2 (ih h))
  · exact .inr (congrArg (fun n : NatIn D => (up n).val) (Subtype.ext h : i = m))

private theorem compare_numbers (i k : NatIn D) :
    MemB D i.val k.val ∨ i = k ∨ MemB D k.val i.val := by
  let P : D → Prop := fun z => MemB D z k.val ∨ z = k.val ∨ MemB D k.val z
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) :=
    bdef_or (bdef_mem (.var 0) (.constant k.val))
      (bdef_or (bdef_eq (.var 0) (.constant k.val)) (bdef_mem (.constant k.val) (.var 0)))
  have hz : P (origin D).val := by
    let Q : D → Prop := fun z => MemB D (origin D).val z ∨ (origin D).val = z
    have dq : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) :=
      bdef_or (bdef_mem (.constant (origin D).val) (.var 0))
        (bdef_eq (.constant (origin D).val) (.var 0))
    exact (induct Q dq (.inr rfl) (fun m hm => .inl ((up_spec m _).2 hm)) k).imp
      id Or.inl
  have hs : ∀ m : NatIn D, P m.val → P (up m).val := by
    intro m hm
    rcases hm with h | h | h
    · exact (up_below m k h).imp id Or.inl
    · exact .inr (.inr ((up_spec m _).2 (.inr h.symm)))
    · exact .inr (.inr ((up_spec m _).2 (.inl h)))
  exact (induct P hd hz hs i).imp id (Or.imp (fun h => Subtype.ext h) id)

private theorem no_loop (x : D) : ¬ MemB D x x := by
  have hp := (props D).pair
  obtain ⟨y, hy, hmin⟩ := (props D).foundation (sing hp x)
    ⟨x, (sing_mem hp x x).2 rfl⟩
  have eq := (sing_mem hp x y).1 hy
  subst y
  exact fun hx => hmin x hx hy

private def earlier (i k : NatIn D) : Prop := MemB D i.val k.val

private instance : IsStrictTotalOrder (NatIn D) earlier where
  toTrichotomous := Std.trichotomous_of_rel_or_eq_or_rel_swap fun {i k} => compare_numbers i k
  irrefl i := no_loop i.val
  trans i k l hik hkl := mem_transitive l k.val hkl i.val hik

instance order (D : BM) : LinearOrder (NatIn D) := by
  classical
  exact linearOrderOfSTO (earlier (D := D))

theorem lt_iff (i k : NatIn D) : i < k ↔ MemB D i.val k.val := Iff.rfl

private theorem up_advance (i : NatIn D) : i < up i :=
  (up_spec i _).2 (.inr rfl)

private theorem up_strict : StrictMono (up (D := D)) := by
  intro i k hik
  exact (up_spec k _).2 (up_below i k hik)

private theorem up_injective : Function.Injective (up (D := D)) :=
  up_strict.injective

/-- A nonempty bounded-definable subclass of omega has a least element.
Foundation supplies a member disjoint from the whole cut. -/
theorem minimum (P : D → Prop)
    (hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)))
    (hne : ∃ i : NatIn D, P i.val) :
    ∃ i : NatIn D, First (fun k : NatIn D => P k.val) i := by
  obtain ⟨A, hA⟩ := boundedCut (props D) (omegaSet D) P hd
  obtain ⟨i, hi⟩ := hne
  obtain ⟨x, hx, hmin⟩ := (props D).foundation A ⟨_, (hA _).2 ⟨mem i, hi⟩⟩
  obtain ⟨hxW, hpx⟩ := (hA x).1 hx
  let n : NatIn D := ⟨x, (mem_omega x).1 hxW⟩
  exact ⟨n, hpx, fun k hk => le_of_not_gt (fun h =>
    hmin k.val ((lt_iff k n).1 h) ((hA _).2 ⟨mem k, hk⟩))⟩

/-! ## A canonical parity bit -/

private def DoubleClosed (C : D) : Prop :=
  MemB D (origin D).val C ∧
  ∀ i : NatIn D, MemB D i.val C → MemB D (up (up i)).val C

private theorem double_bounded (D : BM) :
    BDef (MemB D) (fun v : Fin 1 → D => DoubleClosed (v 0)) := by
  apply bdef_congr (bdef_and (bdef_mem (.constant (origin D).val) (.var 0))
    (bdef_all (.constant (omegaSet D)) (bdef_imp (bdef_mem (.var 1) (.var 0))
      (bdef_all (.constant (omegaSet D)) (bdef_imp
        (bdef_rel_apply (bdef_successor D) (.var 1) (.var 2))
        (bdef_all (.constant (omegaSet D)) (bdef_imp
          (bdef_rel_apply (bdef_successor D) (.var 2) (.var 3))
          (bdef_mem (.var 3) (.var 0)))))))))
  intro v
  change (MemB D (origin D).val (v 0) ∧
    (∀ x, MemB D x (omegaSet D) → MemB D x (v 0) →
      ∀ y, MemB D y (omegaSet D) → Successor (MemB D) x y →
      ∀ z, MemB D z (omegaSet D) → Successor (MemB D) y z → MemB D z (v 0))) ↔ _
  constructor
  · rintro ⟨hz, hstep⟩
    exact ⟨hz, fun i hi =>
      hstep _ (mem i) hi _ (mem (up i)) (up_spec i) _ (mem (up (up i))) (up_spec (up i))⟩
  · rintro ⟨hz, hs⟩
    refine ⟨hz, ?_⟩
    intro x hx hc y _ hy z _ hZ
    let i : NatIn D := ⟨x, (mem_omega x).1 hx⟩
    have eq : y = (up i).val := succ_unique hy (up_spec i)
    rw [eq] at hZ
    rw [succ_unique hZ (up_spec (up i))]
    exact hs i hc

private theorem even_exists (D : BM) :
    ∃ A : D, DoubleClosed A ∧
      ∀ C : D, DoubleClosed C → ∀ i : NatIn D, MemB D i.val A → MemB D i.val C := by
  obtain ⟨P, hP⟩ := (props D).power (omegaSet D)
  let Q : D → Prop := fun x => ∀ C, MemB D C P → DoubleClosed C → MemB D x C
  have hd : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) := by
    apply bdef_congr (bdef_all (.constant P)
      (bdef_imp (bdef_subst (double_bounded D) ![.var 1]) (bdef_mem (.var 0) (.var 1))))
    intro v
    rfl
  obtain ⟨A, hA⟩ := boundedCut (props D) (omegaSet D) Q hd
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · exact (hA _).2 ⟨mem (origin D), fun C _ hC => hC.1⟩
  · intro i hi
    exact (hA _).2 ⟨mem (up (up i)), fun C hc hC =>
      hC.2 i (((hA _).1 hi).2 C hc hC)⟩
  · intro C hc i hi
    obtain ⟨B, hB⟩ := boundedCut (props D) (omegaSet D) (fun x => MemB D x C)
      (bdef_mem (.var 0) (.constant C))
    have hBP := (hP B).2 (fun z hz => ((hB _).1 hz).1)
    have hbc : DoubleClosed B :=
      ⟨(hB _).2 ⟨mem (origin D), hc.1⟩, fun k hk =>
        (hB _).2 ⟨mem (up (up k)), hc.2 k (((hB _).1 hk).2)⟩⟩
    exact ((hB _).1 (((hA _).1 hi).2 B hBP hbc)).2

private def evens (D : BM) : D := Classical.choose (even_exists D)

private theorem evens_closed (D : BM) : DoubleClosed (evens D) :=
  (Classical.choose_spec (even_exists D)).1

private theorem evens_least (C : D) (hc : DoubleClosed C) (i : NatIn D) :
    MemB D i.val (evens D) → MemB D i.val C :=
  (Classical.choose_spec (even_exists D)).2 C hc i

private theorem even_cases (i : NatIn D) (hi : MemB D i.val (evens D)) :
    i = origin D ∨ ∃ k : NatIn D, MemB D k.val (evens D) ∧ up (up k) = i := by
  let Q : D → Prop := fun x =>
    x = (origin D).val ∨ (∃ y, MemB D y (omegaSet D) ∧ MemB D y (evens D) ∧
      ∃ z, MemB D z (omegaSet D) ∧ Successor (MemB D) y z ∧ Successor (MemB D) z x)
  have hd : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) := by
    apply bdef_congr (bdef_or (bdef_eq (.var 0) (.constant (origin D).val))
      (bdef_ex (.constant (omegaSet D)) (bdef_and (bdef_mem (.var 1) (.constant (evens D)))
        (bdef_ex (.constant (omegaSet D))
          (bdef_and (bdef_rel_apply (bdef_successor D) (.var 1) (.var 2))
            (bdef_rel_apply (bdef_successor D) (.var 2) (.var 0)))))))
    intro v
    rfl
  obtain ⟨B, hB⟩ := boundedCut (props D) (omegaSet D) Q hd
  have unpack (k : NatIn D) (hk : MemB D k.val B) :
      k = origin D ∨ ∃ m : NatIn D, MemB D m.val (evens D) ∧ up (up m) = k := by
    rcases ((hB _).1 hk).2 with e | ⟨y, hy, he, z, _, hz, hx⟩
    · exact .inl (Subtype.ext e)
    · let m : NatIn D := ⟨y, (mem_omega y).1 hy⟩
      rw [succ_unique hz (up_spec m)] at hx
      exact .inr ⟨m, he, Subtype.ext (succ_unique (up_spec (up m)) hx)⟩
  have bc : DoubleClosed B := by
    refine ⟨(hB _).2 ⟨mem (origin D), .inl rfl⟩, ?_⟩
    intro k hk
    have he : MemB D k.val (evens D) := by
      rcases unpack k hk with rfl | ⟨m, hm, eq⟩
      · exact (evens_closed D).1
      · exact eq ▸ (evens_closed D).2 m hm
    exact (hB _).2 ⟨mem (up (up k)), .inr ⟨_, mem k, he, _, mem (up k),
      up_spec k, up_spec (up k)⟩⟩
  exact unpack i (evens_least B bc i hi)

private theorem up_ne_origin (i : NatIn D) : up i ≠ origin D := by
  intro e
  have hi : MemB D i.val (up i).val := up_advance i
  rw [e] at hi
  exact empty_origin _ hi

private theorem even_twice (i : NatIn D) :
    MemB D (up (up i)).val (evens D) ↔ MemB D i.val (evens D) := by
  refine ⟨?_, (evens_closed D).2 i⟩
  intro h
  rcases even_cases _ h with e | ⟨k, hk, e⟩
  · exact (up_ne_origin _ e).elim
  · exact up_injective (up_injective e) ▸ hk

private theorem even_toggle (i : NatIn D) :
    MemB D (up i).val (evens D) ↔ ¬ MemB D i.val (evens D) := by
  classical
  let P : D → Prop := fun x => ∀ y, MemB D y (omegaSet D) →
    Successor (MemB D) x y → (MemB D y (evens D) ↔ ¬ MemB D x (evens D))
  have hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_all (.constant (omegaSet D))
      (bdef_imp (bdef_rel_apply (bdef_successor D) (.var 0) (.var 1))
        (bdef_iff (bdef_mem (.var 1) (.constant (evens D)))
          (bdef_not (bdef_mem (.var 0) (.constant (evens D)))))))
    intro v
    rfl
  have base : P (origin D).val := by
    intro y _ hy
    rw [succ_unique hy (up_spec (origin D))]
    have hn : ¬ MemB D (up (origin D)).val (evens D) := by
      intro h
      rcases even_cases _ h with e | ⟨k, _, e⟩
      · exact up_ne_origin _ e
      · exact up_ne_origin k (up_injective e)
    exact iff_of_false hn (fun h => h (evens_closed D).1)
  have step : ∀ k : NatIn D, P k.val → P (up k).val := by
    intro k hk y _ hy
    rw [succ_unique hy (up_spec (up k)), even_twice k, hk _ (mem (up k)) (up_spec k)]
    exact ⟨fun hp hn => hn hp, fun h => Classical.byContradiction h⟩
  exact induct P hd base step i _ (mem (up i)) (up_spec i)

private def bit (i : NatIn D) : Bool := by
  classical
  exact decide (MemB D i.val (evens D))

private theorem bit_true (i : NatIn D) :
    bit i = true ↔ MemB D i.val (evens D) := by
  classical
  simp [bit]

private theorem bit_flip (i : NatIn D) : bit (up i) ≠ bit i := by
  intro he
  by_cases h : MemB D i.val (evens D)
  · exact (even_toggle i).1 ((bit_true _).1 (he.trans ((bit_true i).2 h))) h
  · exact h ((bit_true _).1 (he.symm.trans ((bit_true _).2 ((even_toggle i).2 h))))

/-- The actual clock for the internal order. -/
def clock (D : BM) : Clock (NatIn D) where
  zero := origin D
  next := up
  advance := up_advance
  mono := up_strict.monotone
  pred := pred_exists
  parity := bit
  flip := bit_flip

theorem zero (z : D) : ¬ MemB D z (clock D).zero.val := empty_origin z

theorem successor (i : NatIn D) :
    Successor (MemB D) i.val ((clock D).next i).val := up_spec i

theorem succ_eq {i k : NatIn D} :
    Successor (MemB D) i.val k.val ↔ (clock D).next i = k :=
  ⟨fun s => Subtype.ext (succ_unique (successor i) s), fun h => h ▸ successor i⟩

theorem zero_le (i : NatIn D) : (clock D).zero ≤ i :=
  le_of_not_gt (fun h => zero i.val h)

theorem lt_next_iff (i k : NatIn D) : i < (clock D).next k ↔ i ≤ k := by
  rw [lt_iff, successor k i.val, le_iff_lt_or_eq, lt_iff]
  exact or_congr Iff.rfl ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

theorem next_le_iff (i k : NatIn D) : (clock D).next i ≤ k ↔ i < k := by
  rw [← not_lt, lt_next_iff, not_le]

theorem next_injective (D : BM) : Function.Injective (clock D).next := up_injective

theorem inductionOn (P : D → Prop)
    (hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)))
    (base : P (clock D).zero.val)
    (step : ∀ i : NatIn D, P i.val → P ((clock D).next i).val) (i : NatIn D) :
    P i.val := induct P hd base step i

/-- Take the least upper bound and rule out a strict bound by using
its predecessor. The set of bounds is defined by a bounded quantifier. -/
theorem maximum (P : D → Prop)
    (hd : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)))
    (hne : ∃ i : NatIn D, P i.val)
    (hb : ∃ b : NatIn D, ∀ k : NatIn D, P k.val → k ≤ b) :
    ∃ i : NatIn D, P i.val ∧ ∀ k : NatIn D, P k.val → k ≤ i := by
  let Q : D → Prop := fun x => ∀ y, MemB D y (omegaSet D) → P y → ¬ MemB D x y
  have dq : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) := by
    apply bdef_congr (bdef_all (.constant (omegaSet D))
      (bdef_imp (bdef_subst hd ![.var 1]) (bdef_not (bdef_mem (.var 0) (.var 1)))))
    intro v
    rfl
  have spec (i : NatIn D) : Q i.val ↔ ∀ k : NatIn D, P k.val → k ≤ i :=
    ⟨fun h k hk => le_of_not_gt (h _ (mem k) hk), fun h y hy hp =>
      not_lt_of_ge (h ⟨y, (mem_omega y).1 hy⟩ hp)⟩
  obtain ⟨b, hb⟩ := hb
  obtain ⟨i, hi, hmin⟩ := minimum Q dq ⟨b, (spec b).2 hb⟩
  have htop := (spec i).1 hi
  refine ⟨i, ?_, htop⟩
  by_contra hn
  have lt (k : NatIn D) (hk : P k.val) : k < i :=
    lt_of_le_of_ne (htop k hk) (fun e => hn (e ▸ hk))
  obtain ⟨m, hm⟩ := hne
  have hnz : i ≠ (clock D).zero := ne_of_gt ((zero_le m).trans_lt (lt m hm))
  obtain ⟨p, hp⟩ := (clock D).pred i hnz
  have hpi : p < i := hp ▸ (clock D).advance p
  apply (not_le_of_gt hpi)
  apply hmin p
  apply (spec p).2
  intro k hk
  exact (lt_next_iff k p).1 (hp.symm ▸ lt k hk)

/-! ## Automorphisms of the internal clock -/

section Automorphism

variable (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y)

private def actOn (i : NatIn D) : NatIn D :=
  ⟨j i.val, (holdsAt_auto D j hj numberFormula i.val).2 i.property⟩

private theorem act_onto : Function.Surjective (actOn j hj) := by
  intro i
  obtain ⟨x, hx⟩ := j.surjective i.val
  have hn : holdsAt D numberFormula x :=
    (holdsAt_auto D j hj numberFormula x).1 (hx.symm ▸ i.property)
  exact ⟨⟨x, hn⟩, Subtype.ext hx⟩

private theorem act_zero : actOn j hj (origin D) = origin D := by
  apply Subtype.ext
  apply empty_unique _ empty_origin
  intro y
  obtain ⟨x, rfl⟩ := j.surjective y
  exact fun h => empty_origin x ((hj _ _).1 h)

private theorem act_next (i : NatIn D) :
    actOn j hj (up i) = up (actOn j hj i) := by
  apply Subtype.ext
  apply succ_unique _ (up_spec (actOn j hj i))
  intro y
  obtain ⟨x, rfl⟩ := j.surjective y
  change MemB D (j x) (j (up i).val) ↔
    MemB D (j x) (j i.val) ∨ j x = j i.val
  rw [hj, hj, j.injective.eq_iff, up_spec i]

private theorem act_mono : Monotone (actOn j hj) := by
  intro i k h
  exact le_of_not_gt (fun he => not_lt_of_ge h ((hj k.val i.val).1 he))

/-- Replace membership of j(x) in A by membership of x in the parameter
j⁻¹(A) before applying the bounded induction rule. -/
private theorem act_parity (i : NatIn D) : bit (actOn j hj i) = bit i := by
  let C := j.symm (evens D)
  let Q : D → Prop := fun x => MemB D x C ↔ MemB D x (evens D)
  have dq : BDef (MemB D) (fun v : Fin 1 → D => Q (v 0)) :=
    bdef_iff (bdef_mem (.var 0) (.constant C)) (bdef_mem (.var 0) (.constant (evens D)))
  have spec (k : NatIn D) :
      Q k.val ↔ (MemB D (actOn j hj k).val (evens D) ↔ MemB D k.val (evens D)) := by
    have hc : MemB D (actOn j hj k).val (evens D) ↔ MemB D k.val C := by
      have h := hj k.val C
      have he : j C = evens D := j.apply_symm_apply _
      rw [he] at h
      exact h
    exact iff_congr hc.symm Iff.rfl
  have hz : Q (origin D).val := by
    apply (spec _).2
    rw [act_zero]
  have hs : ∀ k : NatIn D, Q k.val → Q (up k).val := by
    intro k h
    apply (spec _).2
    rw [act_next, even_toggle, even_toggle]
    exact not_congr ((spec k).1 h)
  have e := (bit_true (actOn j hj i)).trans
    (((spec i).1 (induct Q dq hz hs i)).trans (bit_true i).symm)
  cases h₁ : bit (actOn j hj i) <;> cases h₂ : bit i <;>
    simp [h₁, h₂] at e ⊢

/-- The shift preserves parity without fixing every internal number. -/
def shift (D : BM) (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y) :
    ClockShift (clock D) where
  act := actOn j hj
  onto := act_onto j hj
  mono := act_mono j hj
  lt := fun i k => hj i.val k.val
  zero := act_zero j hj
  next := act_next j hj
  parity := act_parity j hj

theorem action (i : NatIn D) : ((shift D j hj).act i).val = j i.val := rfl

end Automorphism
end
end BoffaF.Obstruction.NatIn
