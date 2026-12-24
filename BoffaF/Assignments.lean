import BoffaF.Towers
import BoffaF.TowerIso
import BoffaF.Soundness

/-!
# Internally finite typed assignments

An assignment is a set coding a function on the first m variable labels.
Only the entries on m × r are read. Codes with the same values there
can stand for the same assignment. The table of changes allows every
well-typed replacement of one variable and requires all other values
to agree. Constructing the first assignment uses bounded induction on
the internal prefix length, without simultaneous choice at all levels.
-/

namespace BoffaF.Obstruction
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa
open TowerConstruction NatIn

structure Typing (D : BM) (m k : NatIn D) where
  rel : D → D → Prop
  bounded : BDefRel (MemB D) rel
  typed : ∀ i : NatIn D, i < m → ∃! t : NatIn D, t ≤ k ∧ rel i.val t.val

variable {D : BM} {h : BaseProperties (MemB D)} {r : D} {w : NatIn D → Set D}
  {k m : NatIn D}

structure Assignments (T : Tower D h r w k) (L : Typing D m k) where
  domain : D
  update : D
  inhabited : ∃ ρ, MemB D ρ domain
  read : ∀ ρ, MemB D ρ domain → ∀ i : NatIn D, i < m →
    ∃! x, MemB D x r ∧ ProofTrace.entry ρ i.val x
  typed : ∀ ρ, MemB D ρ domain → ∀ i : NatIn D, i < m →
    ∀ t : NatIn D, t ≤ k → L.rel i.val t.val →
      ∀ x, MemB D x r → ProofTrace.entry ρ i.val x → T.At t.val x
  change : ∀ i : NatIn D, i < m → ∀ ρ τ, MemB D ρ domain → MemB D τ domain →
    (ProofTrace.triple update i.val ρ τ ↔
      ∀ j : NatIn D, j < m → j ≠ i → ∀ x, MemB D x r →
        (ProofTrace.entry ρ j.val x ↔ ProofTrace.entry τ j.val x))
  write : ∀ ρ, MemB D ρ domain → ∀ i : NatIn D, i < m →
    ∀ t : NatIn D, t ≤ k → L.rel i.val t.val → ∀ x, T.At t.val x →
      ∃ τ, MemB D τ domain ∧ ProofTrace.triple update i.val ρ τ ∧
        ProofTrace.entry τ i.val x

namespace AssignmentConstruction
variable (T : Tower D h r w k) (L : Typing D m k)

def Allowed (i x : D) : Prop :=
  ∃ t, MemB D t (omegaSet D) ∧ (MemB D t k.val ∨ t = k.val) ∧
    L.rel i t ∧ T.At t x

theorem allowedDef : BDefRel (MemB D) (Allowed T L) := by
  unfold BDefRel
  apply bdef_congr (bdef_ex (.constant (omegaSet D))
    (bdef_and (bdef_or (bdef_mem (.var 2) (.constant k.val))
      (bdef_eq (.var 2) (.constant k.val)))
      (bdef_and (bdef_rel_apply L.bounded (.var 0) (.var 2))
        (bdef_rel_apply T.atDef (.var 2) (.var 1)))))
  intro v
  rfl

theorem allowed_iff (i : NatIn D) (hi : i < m) (t : NatIn D)
    (ht : t ≤ k) (hit : L.rel i.val t.val) (x : D) :
    Allowed T L i.val x ↔ T.At t.val x := by
  constructor
  · rintro ⟨u,hu,huk,hiu,hx⟩
    let a : NatIn D := ⟨u,(mem_omega u).mp hu⟩
    have hak : a ≤ k := huk.elim (fun e => le_of_lt ((lt_iff a k).mpr e))
      (fun e => le_of_eq (Subtype.ext e))
    have e : a = t := (L.typed i hi).unique ⟨hak,hiu⟩ ⟨ht,hit⟩
    rw [← e]
    exact hx
  · intro hx
    refine ⟨t.val, NatIn.mem t, ?_, hit, hx⟩
    rcases lt_or_eq_of_le ht with hlt | heq
    · exact .inl ((lt_iff t k).mp hlt)
    · exact .inr (congrArg Subtype.val heq)

def Prefix (n ρ : D) : Prop :=
  ∀ i, MemB D i n → ∃ x, MemB D x r ∧ Cell h r ρ i x ∧ Allowed T L i x

theorem prefixDef : BDefRel (MemB D) (Prefix T L) := by
  unfold BDefRel
  apply bdef_congr (bdef_all (.var 0) (bdef_ex (.constant r)
    (bdef_and (cellDef h r (.var 1) (.var 2) (.var 3))
      (bdef_rel_apply (allowedDef T L) (.var 2) (.var 3)))))
  intro v
  rfl

theorem initial {B : D} (bound : Bounds h (omegaSet D) r B)
    (h0 : ∀ x ∈ w (clock D).zero, ∃ z, MemB D z x) :
    ∃ ρ, MemB D ρ B ∧ Prefix T L m.val ρ := by
  let P : D → Prop := fun n => (MemB D n m.val ∨ n = m.val) →
    ∃ ρ, MemB D ρ B ∧ Prefix T L n ρ
  have dp : BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) := by
    apply bdef_congr (bdef_imp
      (bdef_or (bdef_mem (.var 0) (.constant m.val)) (bdef_eq (.var 0) (.constant m.val)))
      (bdef_ex (.constant B) (prefixDef T L)))
    intro v
    rfl
  have base : P (clock D).zero.val := by
    intro _
    obtain ⟨ρ,hρ,_⟩ := bound (fun a _ => a = a) (bdef_eq (.var 0) (.var 0))
    exact ⟨ρ,hρ,fun i hi => (NatIn.zero i hi).elim⟩
  have step (n : NatIn D) (hn : P n.val) : P ((clock D).next n).val := by
    intro hs
    have le : (clock D).next n ≤ m :=
      hs.elim (fun e => le_of_lt ((lt_iff _ m).mpr e)) (fun e => le_of_eq (Subtype.ext e))
    have lt := (next_le_iff n m).mp le
    obtain ⟨ρ,_,ok⟩ := hn (.inl ((lt_iff n m).mp lt))
    obtain ⟨t,⟨ht,hit⟩,_⟩ := L.typed n lt
    obtain ⟨a,⟨ha,ea⟩,_⟩ := T.domain t ht
    obtain ⟨x,hx⟩ := T.inhabited h0 t ht a ha ea
    have tx : T.At t.val x := ⟨a,ha,ea,hx⟩
    obtain ⟨τ,hτ,hcell,keep⟩ := writeCell bound ρ n x
    refine ⟨τ,hτ,?_⟩
    intro j hj
    rcases (successor n j).mp hj with prev | eq
    · let l : NatIn D := ⟨j,below_is_number n j prev⟩
      obtain ⟨b,hb,hc,allow⟩ := ok j prev
      exact ⟨b,hb,keep l ((lt_iff l n).mpr prev) b hc,allow⟩
    · rw [eq]
      exact ⟨x,T.inside _ _ tx,hcell,(allowed_iff T L n lt t ht hit x).mpr tx⟩
  exact inductionOn P dp base step m (.inr rfl)

/-- This relation ignores the old and new values of just one variable. -/
def Agree (m : NatIn D) (r i ρ τ : D) : Prop :=
  ∀ j, MemB D j m.val → j ≠ i → ∀ x, MemB D x r →
    (ProofTrace.entry ρ j x ↔ ProofTrace.entry τ j x)

theorem agreeDef (h : BaseProperties (MemB D)) (m : NatIn D) (r : D) :
    BDef (MemB D) (fun v : Fin 3 → D => Agree m r (v 0) (v 1) (v 2)) := by
  apply bdef_congr (bdef_all (.constant m.val)
    (bdef_imp (bdef_not (bdef_eq (.var 3) (.var 0)))
      (bdef_all (.constant r) (bdef_iff
        (Iteration.entryDef h (.var 1) (.var 3) (.var 4))
        (Iteration.entryDef h (.var 2) (.var 3) (.var 4))))))
  intro v
  rfl

theorem changes (h : BaseProperties (MemB D)) (m : NatIn D) (r U : D) :
    ∃ Z, ∀ i, MemB D i m.val → ∀ ρ τ, MemB D ρ U → MemB D τ U →
      (ProofTrace.triple Z i ρ τ ↔ Agree m r i ρ τ) := by
  obtain ⟨P,hP⟩ := h.power U
  obtain ⟨Q,hQ⟩ := h.power P
  have pairIn (ρ τ : D) (hρ : MemB D ρ U) (hτ : MemB D τ U) :
      MemB D (ordered h.pair ρ τ) Q := by
    apply (hQ _).mpr
    intro u hu
    apply (hP _).mpr
    intro z hz
    rcases (pair_mem h.pair (sing h.pair ρ) (pair h.pair ρ τ) u).mp hu with h₁ | h₁
    · rw [h₁] at hz
      rw [(sing_mem h.pair ρ z).mp hz]
      exact hρ
    · rw [h₁] at hz
      rcases (pair_mem h.pair ρ τ z).mp hz with rfl | rfl
      · exact hρ
      · exact hτ
  let R : D → D → Prop := fun i z =>
    ∃ ρ, MemB D ρ U ∧ ∃ τ, MemB D τ U ∧ ordered h.pair ρ τ = z ∧ Agree m r i ρ τ
  have dr : BDefRel (MemB D) R := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant U) (bdef_ex (.constant U)
      (bdef_and (bdef_ordered h.pair h.ext (.var 2) (.var 3) (.var 1))
        (bdef_subst (agreeDef h m r) ![.var 0,.var 2,.var 3]))))
    intro v
    rfl
  obtain ⟨Z,hZ⟩ := graphCode h m.val Q dr
  refine ⟨Z,?_⟩
  intro i hi ρ τ hρ hτ
  refine (hZ _ _ hi (pairIn ρ τ hρ hτ)).trans ?_
  constructor
  · rintro ⟨a,_,b,_,e,ha⟩
    have eq : (a,b) = (ρ,τ) :=
      ordered_injective h.pair (a₁ := (a,b)) (a₂ := (ρ,τ)) e
    have ea : a = ρ := congrArg Prod.fst eq
    have eb : b = τ := congrArg Prod.snd eq
    rwa [ea,eb] at ha
  · exact fun a => ⟨ρ,hρ,τ,hτ,rfl,a⟩

theorem overwrite {B : D} (bound : Bounds h (omegaSet D) r B)
    {ρ : D} (ok : Prefix T L m.val ρ)
    (i : NatIn D) (x : D) (hx : MemB D x r) (ha : Allowed T L i.val x) :
    ∃ τ, MemB D τ B ∧ Prefix T L m.val τ ∧
      Agree m r i.val ρ τ ∧ ProofTrace.entry τ i.val x := by
  let F : D → D → Prop := fun j y =>
    (j = i.val ∧ y = x) ∨ (j ≠ i.val ∧ ProofTrace.entry ρ j y)
  have df : BDefRel (MemB D) F := by
    unfold BDefRel
    exact bdef_or
      (bdef_and (bdef_eq (.var 0) (.constant i.val)) (bdef_eq (.var 1) (.constant x)))
      (bdef_and (bdef_not (bdef_eq (.var 0) (.constant i.val)))
        (ProofTrace.bounded_entry ρ))
  obtain ⟨τ,hτ,eq⟩ := bound F df
  have same : Agree m r i.val ρ τ := by
    intro j hj ne y hy
    have hm := (mem_omega j).mpr (below_is_number m j hj)
    have e : ProofTrace.entry τ j y ↔ F j y := eq _ _ hm hy
    simpa [F,ne] using e.symm
  refine ⟨τ,hτ,?_,same,(eq _ _ (NatIn.mem i) hx).mpr (.inl ⟨rfl,rfl⟩)⟩
  intro j hj
  by_cases he : j = i.val
  · rw [he]
    refine ⟨x,hx,?_,ha⟩
    intro y hy
    exact (eq _ _ (NatIn.mem i) hy).trans (by simp [F])
  · obtain ⟨y,hy,cy,ay⟩ := ok j hj
    exact ⟨y,hy,fun z hz => (same j hj he z hz).symm.trans (cy z hz),ay⟩

end AssignmentConstruction

open AssignmentConstruction in
theorem internalAssignments (T : Tower D h r w k) (L : Typing D m k)
    (h0 : ∀ x ∈ w (clock D).zero, ∃ z, MemB D z x) :
    Nonempty (Assignments T L) := by
  obtain ⟨B,bound⟩ := graphCodeBound h (omegaSet D) r
  obtain ⟨U,hU⟩ := boundedCut h B (Prefix T L m.val)
    (bdef_rel_apply (prefixDef T L) (.constant m.val) (.var 0))
  obtain ⟨ρ,hρ⟩ := initial T L (B := B) bound h0
  obtain ⟨Z,hZ⟩ := changes h m r U
  refine ⟨⟨U,Z,⟨ρ,(hU ρ).mpr hρ⟩,?_,?_,?_,?_⟩⟩
  · intro d hd i hi
    obtain ⟨x,hx,cell,_⟩ := ((hU d).mp hd).2 i.val ((lt_iff i m).mp hi)
    exact (unique_iff r (ProofTrace.entry d i.val)).mp ⟨x,hx,cell⟩
  · intro d hd i hi t ht hit x hx ex
    obtain ⟨y,_,cell,ay⟩ := ((hU d).mp hd).2 i.val ((lt_iff i m).mp hi)
    rw [(cell x hx).mp ex]
    exact (allowed_iff T L i hi t ht hit y).mp ay
  · intro i hi d e hd he
    refine (hZ _ ((lt_iff i m).mp hi) d e hd he).trans ?_
    constructor
    · intro hde j hj ne
      exact hde _ ((lt_iff j m).mp hj) (fun h' => ne (Subtype.ext h'))
    · intro hde j hj ne
      let a : NatIn D := ⟨j,below_is_number m j hj⟩
      exact hde a ((lt_iff a m).mpr hj) (fun eq => ne (congrArg Subtype.val eq))
  · intro d hd i hi t ht hit x hx
    obtain ⟨τ,hτ,ok,eq,ex⟩ := overwrite T L (B := B) bound ((hU d).mp hd).2 i x
      (T.inside _ _ hx) ((allowed_iff T L i hi t ht hit x).mpr hx)
    have hu := (hU τ).mpr ⟨hτ,ok⟩
    exact ⟨τ,hu,(hZ _ ((lt_iff i m).mp hi) d τ hd hu).mpr eq,ex⟩

end BoffaF.Obstruction
