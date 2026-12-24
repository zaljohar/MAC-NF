import BoffaF.Operations

/-!
# PA on the entire internal omega

The arithmetic language has equality, zero, successor, plus and times.
The induction axioms range over all arithmetic formulas with any finite
number of parameters. The proof uses bounded Separation in the pure set
language, even for formulas with arbitrarily many arithmetic quantifiers.
The final proof transport uses the project's finite tableau soundness.
-/

namespace BoffaF.Obstruction.PA

open StrictHomogeneity StrictHomogeneity.BoundedBoffa NatIn
open FirstOrder Language

inductive Fn : ℕ → Type where
  | zero : Fn 0
  | succ : Fn 1
  | plus : Fn 2
  | times : Fn 2

def lang : Language.{0,0} where
  Functions := Fn
  Relations _ := Empty

abbrev Predicate := lang.BoundedFormula Empty 1

def con (p : Predicate) : lang.Sentence := .all p.not

noncomputable instance arithmetic (D : BM) : lang.Structure (NatIn D) where
  funMap := fun f => by
    cases f with
    | zero => exact fun _ => (clock D).zero
    | succ => exact fun v => (clock D).next (v 0)
    | plus => exact fun v => (addition D).run (v 0) (v 1)
    | times => exact fun v => (multiplication D).run (v 0) (v 1)
  RelMap := fun r => Empty.elim r

def predHolds (D : BM) (p : Predicate) (i : NatIn D) : Prop :=
  p.Realize Empty.elim ![i]

theorem con_iff (D : BM) (p : Predicate) :
    NatIn D ⊨ con p ↔ ∀ i, ¬ predHolds D p i := by
  unfold con Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_all]
  apply forall_congr'
  intro i
  rw [BoundedFormula.realize_not]
  have he : (default : Empty → NatIn D) = Empty.elim := Subsingleton.elim _ _
  have hs : Fin.snoc (default : Fin 0 → NatIn D) i = ![i] := by
    funext k
    fin_cases k
    rfl
  rw [he,hs]
  rfl

section Bounded
variable {D : BM} {m n : ℕ}

private abbrev Env (D : BM) (n : ℕ) := Fin n → NatIn D

private def Small (P : Env D n → Prop) : Prop :=
  ∃ R : (Fin n → D) → Prop, BDef (MemB D) R ∧
    ∀ v, R (Subtype.val ∘ v) ↔ P v

private theorem small_congr {P Q : Env D n → Prop} (hp : Small P)
    (h : ∀ v, P v ↔ Q v) : Small Q := by
  obtain ⟨R,hr,e⟩ := hp
  exact ⟨R,hr,fun v => (e v).trans (h v)⟩

private theorem small_and {P Q : Env D n → Prop} (hp : Small P) (hq : Small Q) :
    Small (fun v => P v ∧ Q v) := by
  obtain ⟨R,hr,e⟩ := hp
  obtain ⟨S,hs,g⟩ := hq
  exact ⟨_,bdef_and hr hs,fun v => and_congr (e v) (g v)⟩

private theorem small_imp {P Q : Env D n → Prop} (hp : Small P) (hq : Small Q) :
    Small (fun v => P v → Q v) := by
  obtain ⟨R,hr,e⟩ := hp
  obtain ⟨S,hs,g⟩ := hq
  exact ⟨_,bdef_imp hr hs,fun v => imp_congr (e v) (g v)⟩

private theorem small_all {P : Env D (n+1) → Prop} (hp : Small P) :
    Small (fun v : Env D n => ∀ y, P (Fin.snoc v y)) := by
  obtain ⟨R,hr,e⟩ := hp
  refine ⟨_, bdef_all (.constant (omegaSet D)) hr, fun v => ?_⟩
  have eq (y : NatIn D) : R (Fin.snoc (Subtype.val ∘ v) y.val) ↔ P (Fin.snoc v y) := by
    rw [← Fin.comp_snoc]
    exact e _
  constructor
  · exact fun h y => (eq y).mp (h _ (NatIn.mem y))
  · intro h a ha
    let y : NatIn D := ⟨a,(mem_omega _).mp ha⟩
    exact (eq y).mpr (h y)

private theorem small_ex {P : Env D (n+1) → Prop} (hp : Small P) :
    Small (fun v : Env D n => ∃ y, P (Fin.snoc v y)) := by
  obtain ⟨R,hr,e⟩ := hp
  refine ⟨_, bdef_ex (.constant (omegaSet D)) hr, fun v => ?_⟩
  have eq (y : NatIn D) : R (Fin.snoc (Subtype.val ∘ v) y.val) ↔ P (Fin.snoc v y) := by
    rw [← Fin.comp_snoc]
    exact e _
  constructor
  · rintro ⟨a,ha,h⟩
    let y : NatIn D := ⟨a,(mem_omega _).mp ha⟩
    exact ⟨y,(eq y).mp h⟩
  · rintro ⟨y,h⟩
    exact ⟨_, NatIn.mem y, (eq y).mpr h⟩

private def HasGraph (f : Env D n → NatIn D) : Prop :=
  ∀ {m : ℕ} (s : Fin n → Fin m) (k : Fin m),
    Small (fun v : Env D m => f (v ∘ s) = v k)

private theorem const_graph (a : NatIn D) : HasGraph (fun _ : Env D n => a) :=
  fun _ k => ⟨_,bdef_eq (.constant a.val) (.var k),
    fun _ => ⟨Subtype.ext,congrArg Subtype.val⟩⟩

private theorem var_graph (i : Fin n) : HasGraph (fun v : Env D n => v i) :=
  fun s k => ⟨_,bdef_eq (.var (s i)) (.var k),
    fun _ => ⟨Subtype.ext,congrArg Subtype.val⟩⟩

private theorem succ_graph {f : Env D n → NatIn D} (hf : HasGraph f) :
    HasGraph (fun v => (clock D).next (f v)) := by
  intro m s k
  have step : Small (fun v : Env D (m+1) => (clock D).next (v (Fin.last m)) = v k.castSucc) :=
    ⟨_,bdef_rel_apply (bdef_successor D) (.var (Fin.last m)) (.var k.castSucc),
      fun _ => NatIn.succ_eq⟩
  apply small_congr (small_ex (small_and (hf (Fin.castSucc ∘ s) (Fin.last m)) step))
  intro v
  have hv (x : NatIn D) : Fin.snoc v x ∘ Fin.castSucc ∘ s = v ∘ s := by
    funext i
    simp
  simp only [hv,Fin.snoc_last,Fin.snoc_castSucc]
  exact ⟨fun ⟨x,hx,he⟩ => (congrArg (clock D).next hx).trans he,fun h => ⟨_,rfl,h⟩⟩

private theorem binary_graph (A : Rule D) {f g : Env D n → NatIn D}
    (hf : HasGraph f) (hg : HasGraph g) : HasGraph (fun v => A.run (f v) (g v)) := by
  intro m s k
  let u := (Fin.last m).castSucc
  let w := Fin.last (m+1)
  let t : Fin n → Fin (m+2) := fun i => (s i).castSucc.castSucc
  have step : Small (fun v : Env D (m+2) => A.run (v u) (v w) = v k.castSucc.castSucc) :=
    ⟨_, apply3 A.graphBD (.var u) (.var w) (.var k.castSucc.castSucc),
      fun _ => A.graph_iff _ _ _⟩
  apply small_congr (small_ex (small_ex (small_and (hf t u) (small_and (hg t w) step))))
  intro v
  have hv (x y : NatIn D) : Fin.snoc (Fin.snoc v x) y ∘ t = v ∘ s := by
    funext i
    simp [t]
  simp only [hv,u,w,Fin.snoc_castSucc,Fin.snoc_last]
  constructor
  · rintro ⟨x,y,hx,hy,he⟩
    exact (congrArg₂ A.run hx hy).trans he
  · exact fun h => ⟨_,_,rfl,rfl,h⟩

private theorem term_graph {α : Type} (v : α → NatIn D)
    (t : lang.Term (α ⊕ Fin n)) :
    HasGraph (fun w => t.realize (Sum.elim v w)) := by
  induction t with
  | var a =>
    cases a with
    | inl i => exact const_graph (v i)
    | inr i => exact var_graph i
  | func f ts ih =>
    cases f with
    | zero => exact const_graph (clock D).zero
    | succ => exact fun s k =>
      succ_graph (f := fun w => (ts 0).realize (Sum.elim v w)) (ih 0) s k
    | plus => exact fun s k =>
      binary_graph (addition D) (f := fun w => (ts 0).realize (Sum.elim v w)) (g := fun w => (ts 1).realize (Sum.elim v w)) (ih 0) (ih 1) s k
    | times => exact fun s k =>
      binary_graph (multiplication D) (f := fun w => (ts 0).realize (Sum.elim v w)) (g := fun w => (ts 1).realize (Sum.elim v w)) (ih 0) (ih 1) s k

private theorem small_equal {f g : Env D n → NatIn D} (hf : HasGraph f) (hg : HasGraph g) :
    Small (fun v => f v = g v) := by
  apply small_congr (small_ex (small_and (hf Fin.castSucc (Fin.last n))
    (hg Fin.castSucc (Fin.last n))))
  intro v
  have hv (x : NatIn D) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp only [hv, Fin.snoc_last]
  exact ⟨fun ⟨_,hx,hy⟩ => hx.trans hy.symm, fun h => ⟨_,h,rfl⟩⟩

private theorem formula_small {α : Type} (v : α → NatIn D)
    (φ : lang.BoundedFormula α n) :
    Small (fun w => φ.Realize v w) := by
  induction φ with
  | falsum => exact ⟨fun _ => False, ⟨.bot,.bot,fun _ => Iff.rfl⟩, fun _ => Iff.rfl⟩
  | equal a b => exact small_equal (term_graph v a) (term_graph v b)
  | rel r _ => exact Empty.elim r
  | imp _ _ ih ig => exact small_imp ih ig
  | all _ ih => exact small_all ih

/-- The arithmetic bounded-definition theorem at arbitrary arity.
The free parameters may be arbitrary elements of this model's omega. -/
theorem arithmetic_bounded {α : Type} (v : α → NatIn D)
    (φ : lang.BoundedFormula α n) :
    ∃ R : (Fin n → D) → Prop, BDef (MemB D) R ∧
      ∀ w : Fin n → NatIn D, R (Subtype.val ∘ w) ↔ φ.Realize v w :=
  formula_small v φ

theorem unary_bounded {α : Type} (v : α → NatIn D)
    (φ : lang.BoundedFormula α 1) :
    ∃ P : D → Prop, BDef (MemB D) (fun w : Fin 1 → D => P (w 0)) ∧
      ∀ i : NatIn D, P i.val ↔ φ.Realize v ![i] := by
  obtain ⟨R,hr,e⟩ := formula_small v φ
  refine ⟨fun a => R ![a], ?_, ?_⟩
  · apply bdef_congr hr
    intro w
    have h : w = ![w 0] := by funext k; fin_cases k; rfl
    exact iff_of_eq (congrArg R h)
  · intro i
    have h : (Subtype.val ∘ ![i]) = ![i.val] := by funext k; fin_cases k; rfl
    exact (iff_of_eq (congrArg R h.symm)).trans (e ![i])

theorem pred_bounded (D : BM) (p : Predicate) :
    ∃ P : D → Prop, BDef (MemB D) (fun v : Fin 1 → D => P (v 0)) ∧
      ∀ i : NatIn D, P i.val ↔ predHolds D p i :=
  unary_bounded (D := D) Empty.elim p

theorem least_proof (D : BM) (p : Predicate) (h : ∃ i, predHolds D p i) :
    ∃ i, First (predHolds D p) i := by
  obtain ⟨P,hd,hp⟩ := pred_bounded D p
  obtain ⟨i,hi⟩ := h
  obtain ⟨k,hk,hm⟩ := NatIn.minimum P hd ⟨i,(hp i).mpr hi⟩
  exact ⟨k, (hp k).mp hk, fun j hj => hm j ((hp j).mpr hj)⟩

end Bounded

/-- Move all number coordinates of an arithmetic relation simultaneously. -/
theorem arithmetic_auto (D : BM) (j : D ≃ D)
    (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y) {n : ℕ}
    (p : lang.BoundedFormula Empty n) (w : Fin n → NatIn D) :
    p.Realize Empty.elim ((shift D j hj).act ∘ w) ↔ p.Realize Empty.elim w := by
  let J := shift D j hj
  have ha (x y) : J.act ((addition D).run x y) = (addition D).run (J.act x) (J.act y) :=
    (addition D).run_map j hj (fun _ => rfl) (fun _ y => J.next y) x y
  have hm (x y) : J.act ((multiplication D).run x y) =
      (multiplication D).run (J.act x) (J.act y) :=
    (multiplication D).run_map j hj (fun _ => J.zero) (fun x y => ha y x) x y
  have hi : Function.Injective J.act :=
    (show StrictMono J.act from fun a b hab => (J.lt a b).mpr hab).injective
  let e : NatIn D ≃[lang] NatIn D := {
    toEquiv := _root_.Equiv.ofBijective J.act ⟨hi,J.onto⟩
    map_fun' := by
      intro n f v
      cases f with
      | zero => exact J.zero
      | succ => exact J.next _
      | plus => exact ha _ _
      | times => exact hm _ _
    map_rel' := by
      intro n r
      exact Empty.elim r }
  have hv : (⇑e ∘ (Empty.elim : Empty → NatIn D)) = Empty.elim := Subsingleton.elim _ _
  have h := StrongHomClass.realize_boundedFormula e p (v := Empty.elim) (xs := w)
  rw [hv] at h
  exact h

theorem pred_auto (D : BM) (j : D ≃ D)
    (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y) (p : Predicate) (i : NatIn D) :
    predHolds D p ((shift D j hj).act i) ↔ predHolds D p i := by
  have h := arithmetic_auto D j hj p ![i]
  have hw : (shift D j hj).act ∘ ![i] = ![(shift D j hj).act i] := by
    funext k
    fin_cases k
    rfl
  rw [hw] at h
  exact h

section Axioms
variable {n : ℕ} {α : Type}

def z : lang.Term α := .func Fn.zero Fin.elim0
def s (a : lang.Term α) : lang.Term α := .func Fn.succ ![a]
def plus (a b : lang.Term α) : lang.Term α := .func Fn.plus ![a,b]
def times (a b : lang.Term α) : lang.Term α := .func Fn.times ![a,b]

def close (φ : lang.Formula (Fin n)) : lang.Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin n → Empty ⊕ Fin n) φ).alls

def noZero : lang.Sentence :=
  close (n := 1) ((s (.var 0)).equal z).not

def injective : lang.Sentence :=
  close (n := 2) (((s (.var 0)).equal (s (.var 1))).imp
    (Term.equal (.var 0) (.var 1)))

def plusZero : lang.Sentence :=
  close (n := 1) ((plus (.var 0) z).equal (.var 0))

def plusSucc : lang.Sentence :=
  close (n := 2) ((plus (.var 0) (s (.var 1))).equal (s (plus (.var 0) (.var 1))))

def timesZero : lang.Sentence :=
  close (n := 1) ((times (.var 0) z).equal z)

def timesSucc : lang.Sentence :=
  close (n := 2) ((times (.var 0) (s (.var 1))).equal
    (plus (times (.var 0) (.var 1)) (.var 0)))

abbrev Family (n : ℕ) := lang.Formula (Fin n ⊕ Fin 1)

def bindLast (φ : Family n) : lang.BoundedFormula (Fin n) 1 :=
  BoundedFormula.relabel (id : Fin n ⊕ Fin 1 → Fin n ⊕ Fin 1) φ

def atZero (φ : Family n) : lang.Formula (Fin n) :=
  φ.subst (Sum.elim Term.var (fun _ => z))

def atSucc (φ : Family n) : Family n :=
  φ.subst (Sum.elim (fun i => .var (.inl i)) (fun i => s (.var (.inr i))))

def inductionSentence (φ : Family n) : lang.Sentence :=
  close ((atZero φ).imp (((bindLast φ).imp (bindLast (atSucc φ))).alls.imp
    (bindLast φ).alls))

inductive Axiom : lang.Sentence → Prop where
  | nz : Axiom noZero
  | inj : Axiom injective
  | add0 : Axiom plusZero
  | addS : Axiom plusSucc
  | mul0 : Axiom timesZero
  | mulS : Axiom timesSucc
  | ind {k : ℕ} (φ : Family k) : Axiom (inductionSentence φ)

def theory : lang.Theory := {σ | Axiom σ}

private theorem close_iff (D : BM) (φ : lang.Formula (Fin n)) :
    NatIn D ⊨ close φ ↔ ∀ v : Fin n → NatIn D, φ.Realize v := by
  unfold close Sentence.Realize
  rw [BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr φ

private theorem bind_iff (D : BM) (φ : Family n)
    (v : Fin n → NatIn D) (w : Fin 1 → NatIn D) :
    (bindLast φ).Realize v w ↔ φ.Realize (Sum.elim v w) := by
  unfold bindLast
  rw [BoundedFormula.realize_relabel, Formula.Realize,
    Function.comp_id, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id,
    Subsingleton.elim (w ∘ (Fin.natAdd 1 : Fin 0 → Fin 1)) default]

private theorem atZero_iff (D : BM) (φ : Family n) (v : Fin n → NatIn D) :
    (atZero φ).Realize v ↔ (bindLast φ).Realize v ![(clock D).zero] := by
  rw [bind_iff]
  unfold atZero Formula.Realize
  rw [BoundedFormula.realize_subst]
  have hv :
      (fun a : Fin n ⊕ Fin 1 =>
        (Sum.elim (Term.var (L := lang)) (fun _ => z) a).realize v) =
      Sum.elim v ![(clock D).zero] := by
    funext a
    cases a with
    | inl i => rfl
    | inr i => fin_cases i; rfl
  rw [hv]

private theorem atSucc_iff (D : BM) (φ : Family n) (v : Fin n → NatIn D) (i : NatIn D) :
    (bindLast (atSucc φ)).Realize v ![i] ↔
      (bindLast φ).Realize v ![(clock D).next i] := by
  rw [bind_iff,bind_iff]
  unfold atSucc Formula.Realize
  rw [BoundedFormula.realize_subst]
  have hv :
      (fun a : Fin n ⊕ Fin 1 =>
        (Sum.elim (fun k => Term.var (.inl k)) (fun k => s (.var (.inr k))) a).realize
          (Sum.elim v ![i])) =
      Sum.elim v ![(clock D).next i] := by
    funext a
    cases a with
    | inl k => rfl
    | inr k => fin_cases k; rfl
  rw [hv]

theorem induction_model (D : BM) (φ : Family n) : NatIn D ⊨ inductionSentence φ := by
  unfold inductionSentence
  rw [close_iff]
  intro v
  rw [Formula.realize_imp, Formula.realize_imp, atZero_iff,
    BoundedFormula.realize_alls, BoundedFormula.realize_alls]
  intro h0 hs w
  obtain ⟨P,hd,he⟩ := unary_bounded v (bindLast φ)
  have h : ∀ i : NatIn D, P i.val := by
    refine NatIn.inductionOn P hd ((he _).mpr h0) ?_
    intro i hi
    have hstep := BoundedFormula.realize_imp.mp (hs ![i])
    exact (he _).mpr ((atSucc_iff D φ v i).mp (hstep ((he i).mp hi)))
  have hw : ![w 0] = w := by funext k; fin_cases k; rfl
  have result := (he (w 0)).mp (h (w 0))
  rwa [hw] at result

/-- Every model of the source theory, including models with nonstandard
integers, supplies a model of the ordinary first-order PA scheme. -/
theorem model (D : BM) : NatIn D ⊨ theory := by
  constructor
  intro σ h
  change Axiom σ at h
  cases h with
  | nz =>
    unfold noZero
    rw [close_iff]
    intro v
    rw [Formula.realize_not,Formula.realize_equal]
    exact next_ne_zero (v 0)
  | inj =>
    unfold injective
    rw [close_iff]
    intro v
    rw [Formula.realize_imp, Formula.realize_equal, Formula.realize_equal]
    exact fun e => NatIn.next_injective D (a₁ := v 0) (a₂ := v 1) e
  | add0 =>
    unfold plusZero
    rw [close_iff]
    intro v
    rw [Formula.realize_equal]
    exact (addition D).run_zero (v 0)
  | addS =>
    unfold plusSucc
    rw [close_iff]
    intro v
    rw [Formula.realize_equal]
    exact (addition D).run_next (v 0) (v 1)
  | mul0 =>
    unfold timesZero
    rw [close_iff]
    intro v
    rw [Formula.realize_equal]
    exact (multiplication D).run_zero (v 0)
  | mulS =>
    unfold timesSucc
    rw [close_iff]
    intro v
    rw [Formula.realize_equal]
    exact (multiplication D).run_next (v 0) (v 1)
  | ind φ => exact induction_model D φ

end Axioms

/-- Transport by soundness against the arithmetic reduct of the given
model. The statement concerns the finite derivations in Completeness.lean. -/
theorem transport (σ : lang.Sentence) (h : Ground.Derivation (theory ∪ {σ.not}) [])
    (D : BM) : NatIn D ⊨ σ := by
  by_contra bad
  letI : Nonempty (NatIn D) := ⟨(clock D).zero⟩
  haveI : NatIn D ⊨ theory ∪ {σ.not} :=
    Theory.model_union_iff.mpr ⟨model D,Theory.model_singleton_iff.mpr
      ((Sentence.realize_not _).mpr bad)⟩
  exact Ground.soundness (Theory.Model.isSatisfiable (NatIn D)) h

theorem obstruction {nf source : Predicate}
    (counter : ∃ D : BM, (∀ i, ¬ predHolds D nf i) ∧ ∃ i, predHolds D source i) :
    ¬ Ground.Derivation (theory ∪ {((con nf).imp (con source)).not}) [] := by
  rintro h
  obtain ⟨D,hnf,i,hi⟩ := counter
  have imp := (Sentence.realize_imp _).mp (transport ((con nf).imp (con source)) h D)
  exact (con_iff D source).mp (imp ((con_iff D nf).mpr hnf)) i hi

end BoffaF.Obstruction.PA
