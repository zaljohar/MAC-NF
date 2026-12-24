import ProofCoding.EmbedB
import ProofCoding.Semantic

/-!
# Soundness of the two axiom recognizers

Numerical formulas are interpreted directly in the given structure. For
Separation we reconstruct a bounded formula **before** the two additional
levels were inserted. In the bounded universal rule, the guard has the
old context, so it cannot contain the newly bound variable.
-/

namespace ProofCoding.Num.AxSound
open FirstOrder Language StrictHomogeneity
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa
open BoffaF.Obstruction

noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

attribute [local irreducible] ProofCoding.join

variable {n : ℕ}

private def firstN {A : Type} (n : ℕ) (v : ℕ → A) : Fin n → A :=
  fun i => v i.val

private theorem firstN_snoc {A : Type} (n : ℕ) (v : ℕ → A) (x : A) :
    firstN (n+1) (Function.update v n x) = Fin.snoc (firstN n v) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [firstN]
  · simp only [firstN,Fin.snoc_castSucc,Fin.val_castSucc,
      Function.update_of_ne j.isLt.ne]

/-! The source signature has one unary function and one binary relation. -/

def model (M : BM) : Sem where
  D := M
  d0 := Classical.choice (inferInstance : Nonempty M)
  E := MemB M
  j := ExactFO.shift (C := Empty) M

private def termCode (a : ExactFO.Tm Empty n) :=
  Expr.eval (inputs 0 0) (Program.bTerm a)

private theorem term_closed (u : ℕ → ℕ) (a : ExactFO.Tm Empty n) :
    Expr.eval u (Program.bTerm a) = termCode a := by
  induction a with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => rfl
  | func f ts ih =>
    cases f with
    | named e => exact e.elim
    | shift => exact congrArg sh (ih 0)

theorem form_closed (u : ℕ → ℕ) (p : ExactFO.BF Empty n) :
    Expr.eval u (Program.bForm p) = quoteB p := by
  induction p with
  | falsum => rfl
  | equal x y => exact congrArg₂ eqn (term_closed u x) (term_closed u y)
  | rel r ts =>
    cases r with
    | membership => exact congrArg₂ mem (term_closed u (ts 0)) (term_closed u (ts 1))
  | imp p q hp hq => exact congrArg₂ imp hp hq
  | all p hp => exact congrArg allF hp

private theorem term_iff (M : BM) (v : ℕ → M) (a : ExactFO.Tm Empty n) :
    (model M).tm v (termCode a) = ExactFO.val a (firstN n v) := by
  induction a with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact (model M).tm_vr v i.val
  | func f ts ih =>
    cases f with
    | named e => exact e.elim
    | shift =>
      have eq : ts = ![ts 0] := by funext i; fin_cases i; rfl
      change (model M).tm v (sh (termCode (ts 0))) =
        ExactFO.val (C := Empty) (.func ExactFO.Fn.shift ts) (firstN n v)
      rw [Sem.tm_sh,ih 0]
      exact (ExactFO.val_f (ts 0) (firstN n v)).symm.trans
        (congrArg (fun t => ExactFO.val (C := Empty) (.func ExactFO.Fn.shift t) (firstN n v)) eq.symm)

theorem model_formula (M : BM) (p : ExactFO.BF Empty n) (v : ℕ → M) :
    (model M).fm v n (quoteB p) ↔ ExactFO.sat p (firstN n v) := by
  induction p generalizing v with
  | falsum => exact (model M).fm_fals v _
  | @equal n x y =>
    change (model M).fm v n (eqn (termCode x) (termCode y)) ↔
      ExactFO.val x (firstN n v) = ExactFO.val y (firstN n v)
    rw [Sem.fm_eqn,term_iff,term_iff]
  | @rel n _ r ts =>
    cases r with
    | membership =>
      have eq : ts = ![ts 0,ts 1] := by funext i; fin_cases i <;> rfl
      change (model M).fm v n (mem (termCode (ts 0)) (termCode (ts 1))) ↔
        ExactFO.sat (C := Empty) (.rel RelationSymbol.membership ts) (firstN n v)
      rw [Sem.fm_mem,term_iff,term_iff]
      exact (ExactFO.sat_mem (ts 0) (ts 1) (firstN n v)).symm.trans
        (iff_of_eq (congrArg
          (fun t => ExactFO.sat (C := Empty) (.rel RelationSymbol.membership t) (firstN n v)) eq.symm))
  | @imp n p q hp hq =>
    exact ((model M).fm_imp v n (quoteB p) (quoteB q)).trans
      (imp_congr (hp v) (hq v))
  | @all n p hp =>
    refine ((model M).fm_allF v n (quoteB p)).trans ?_
    rw [ExactFO.sat_all]
    apply forall_congr'
    intro x
    exact (hp (Function.update v n x)).trans
      (by rw [firstN_snoc])

theorem true_iff (M : BM) (φ : BLang.Sentence) :
    (model M).TrueAt (quoteB φ) ↔ M ⊨ φ := by
  rw [ExactFO.sentence_eval,Sem.TrueAt,model_formula]
  have h : firstN 0 (fun _ => (model M).d0) = (Fin.elim0 : Fin 0 → M) :=
    Subsingleton.elim _ _
  rw [h]

theorem hB (M : BM) : ∀ φ ∈ B, (model M).TrueAt (quoteB φ) :=
  fun φ h => (true_iff M φ).mpr (Theory.realize_sentence_of_mem B h)

/-! The NF input is a single closed formula in a pure signature. -/

abbrev NFModel := Theory.ModelType.{0,0,0} BoffaF.FO.nfTheory

def nfModel (M : NFModel) : Sem where
  D := M
  d0 := Classical.choice (inferInstance : Nonempty M)
  E := BoffaF.FO.elem false M
  j := id

private theorem nf_term (M : NFModel) (u : ℕ → ℕ) (v : ℕ → M) (a : BoffaF.FO.T false n) :
    (nfModel M).tm v (Expr.eval u (Program.nfTerm a)) = BoffaF.FO.value a (firstN n v) := by
  cases a with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact (nfModel M).tm_vr v i.val
  | func f ts => cases f

theorem nf_formula (M : NFModel) (u : ℕ → ℕ) (p : BoffaF.FO.P false n) (v : ℕ → M) :
    (nfModel M).fm v n (Expr.eval u (Program.nfForm p)) ↔
    BoffaF.FO.sat p (firstN n v) := by
  induction p generalizing v with
  | falsum => exact (nfModel M).fm_fals v _
  | @equal n x y =>
    change (nfModel M).fm v n (eqn (Expr.eval u (Program.nfTerm x))
      (Expr.eval u (Program.nfTerm y))) ↔
      BoffaF.FO.value x (firstN n v) = BoffaF.FO.value y (firstN n v)
    rw [Sem.fm_eqn,nf_term,nf_term]
  | @rel n _ r ts =>
    cases r with
    | member =>
      have eq : ts = ![ts 0,ts 1] := by funext i; fin_cases i <;> rfl
      change (nfModel M).fm v n (mem (Expr.eval u (Program.nfTerm (ts 0)))
        (Expr.eval u (Program.nfTerm (ts 1)))) ↔
        BoffaF.FO.sat (b := false) (.rel BoffaF.FO.Rel.member ts) (firstN n v)
      rw [Sem.fm_mem,nf_term,nf_term]
      exact (BoffaF.FO.sat_mem (ts 0) (ts 1) (firstN n v)).symm.trans
        (iff_of_eq (congrArg
          (fun t => BoffaF.FO.sat (b := false) (.rel BoffaF.FO.Rel.member t) (firstN n v)) eq.symm))
  | @imp n p q hp hq =>
    exact ((nfModel M).fm_imp v n (Expr.eval u (Program.nfForm p))
      (Expr.eval u (Program.nfForm q))).trans (imp_congr (hp v) (hq v))
  | @all n p hp =>
    refine ((nfModel M).fm_allF v n (Expr.eval u (Program.nfForm p))).trans ?_
    rw [BoffaF.FO.sat_all]
    apply forall_congr'
    intro x
    exact (hp (Function.update v n x)).trans
      (by rw [firstN_snoc])

theorem nf_input (M : NFModel) (u : ℕ → ℕ) :
    (nfModel M).TrueAt (Expr.eval u Program.nfInput) := by
  have hh : M ⊨ BoffaF.FO.nfSentence :=
    Theory.realize_sentence_of_mem BoffaF.FO.nfTheory (Set.mem_singleton _)
  have h : firstN 0 (fun _ => (nfModel M).d0) = (Fin.elim0 : Fin 0 → M) :=
    Subsingleton.elim _ _
  rw [Sem.TrueAt,Program.nfInput,nf_formula,h]
  exact (BoffaF.FO.sent_eval _).mp hh

/-! Fixed axioms. Dependence on the arithmetic substitution is eliminated
by induction on the input formula, without evaluating the numeral for
the entire sentence. -/

theorem fixed (s : Sem) (hb : ∀ φ ∈ B, s.TrueAt (quoteB φ))
    (extra : ℕ → Prop) (K : ℕ → List ℕ → Prop)
    (e : Expr) (he : e ∈ Program.bFixed) (v : ℕ → ℕ) :
    s.fact extra K (ax (Expr.eval v e)) := by
  apply (s.fact_ax extra K _).mpr
  have pure (φ : Fml Empty 0) (hφ : MacLane.BaseAxiom φ) :
      s.TrueAt (Expr.eval v (Program.pureSentence φ)) := by
    rw [Quote.pure_eval,← Quote.quote_sentence]
    exact hb _ (Or.inl ⟨φ,hφ,rfl⟩)
  have source (φ : BLang.Sentence) (hφ : φ ∈ B) :
      s.TrueAt (Expr.eval v (Program.bForm φ)) := by
    rw [form_closed]
    exact hb _ hφ
  simp only [Program.bFixed,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact pure _ .ext
  · exact pure _ .empty
  · exact pure _ .pair
  · exact pure _ .union
  · exact pure _ .power
  · exact pure _ .infinity
  · exact pure _ .foundation
  · exact pure _ .transitive
  · exact pure _ .rank
  · exact source ExactFO.Source.bijectiveAx (Or.inr (Or.inl rfl))
  · exact source ExactFO.Source.automorphismAx (Or.inr (Or.inr (Or.inl rfl)))
  · exact source (ExactFO.Source.cardinalAx MacLane.cmp) (Or.inr (Or.inr (Or.inr rfl)))

open EmbedB (Displaced under_binder guard_code quantify close_code)

/-- A variable must correspond to a level in the old context. -/
def Variable (c n x : ℕ) : Prop :=
  ∃ a : Atom Empty n, ∀ f : Fin n → Fin (n+2), Displaced c f → Quote.atom (a.rename f) = x

/-- A syntactically bounded formula with the prescribed displacement. -/
def Bounded (c n p : ℕ) : Prop :=
  ∃ φ : Fml Empty n, Delta0 φ ∧
    ∀ f : Fin n → Fin (n+2), Displaced c f → Quote.plain (φ.rename f) = p

/-- The other tags remain available to the arithmetic query interpreter. -/
def Aux (K : ℕ → List ℕ → Prop) (i : ℕ) (xs : List ℕ) : Prop :=
  if i ≤ 26 then
    match i,xs with
    | 24,[c,m,x] => Variable c m x
    | 25,[c,m,p] => Bounded c m p
    | 26,[m,x,y] => quantify m x = y
    | _,_ => False
  else K i xs

theorem Aux_other (K : ℕ → List ℕ → Prop) {i : ℕ} {xs : List ℕ}
    (hi : 26 < i) : Aux K i xs ↔ K i xs := by
  unfold Aux
  rw [if_neg (not_le.mpr hi)]

section Inversion
variable {c x y i : ℕ}

theorem var_before (h : i < c) (hi : i < n) : Variable c n (vr i) := by
  refine ⟨.var ⟨i,hi⟩,fun f hf => ?_⟩
  change vr (f ⟨i,hi⟩).val = vr i
  rw [hf ⟨i,hi⟩]
  exact congrArg vr (if_pos h)

theorem var_after (h : c < i+1) (hi : i < n) : Variable c n (vr (i+1+1)) := by
  refine ⟨.var ⟨i,hi⟩,fun f hf => ?_⟩
  change vr (f ⟨i,hi⟩).val = vr (i+1+1)
  rw [hf ⟨i,hi⟩]
  exact congrArg vr (if_neg (not_lt.mpr (Nat.le_of_lt_succ h)))

theorem bounded_eq (a : Variable c n x) (b : Variable c n y) :
    Bounded c n (eqn x y) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨.equal u v,.equal u v,fun f hf => congrArg₂ eqn (hu f hf) (hv f hf)⟩

theorem bounded_mem (a : Variable c n x) (b : Variable c n y) :
    Bounded c n (mem x y) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨.mem u v,.mem u v,fun f hf => congrArg₂ mem (hu f hf) (hv f hf)⟩

theorem bounded_imp (a : Bounded c n x) (b : Bounded c n y) :
    Bounded c n (imp x y) := by
  obtain ⟨u,du,hu⟩ := a
  obtain ⟨v,dv,hv⟩ := b
  exact ⟨.imp u v,.imp du dv,fun f hf => congrArg₂ imp (hu f hf) (hv f hf)⟩

theorem bounded_all (a : Variable c n x) (b : Bounded c (n+1) y) (le : c < n+1) :
    Bounded c n (allF (imp (mem (vr (n+1+1)) x) y)) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,dv,hv⟩ := b
  refine ⟨_,Delta0.ball u dv,fun f hf => ?_⟩
  change allF (imp (mem (vr ((StrictHomogeneity.extend f) (Fin.last n)).val)
    (Quote.atom ((u.rename Fin.castSucc).rename (StrictHomogeneity.extend f))))
    (Quote.plain (v.rename (StrictHomogeneity.extend f)))) = _
  rw [guard_code,hu f hf,hv _ (under_binder hf (Nat.le_of_lt_succ le)),
      StrictHomogeneity.extend_last,Fin.val_last]

theorem separation_source (a : Bounded c (c+1) x)
    (b : quantify (c+1) (sepOpen c x) = y) :
    ∃ φ ∈ B, quoteB φ = y := by
  obtain ⟨φ,dφ,hφ⟩ := a
  let f : Fin (c+1) → Fin ((c+1)+2) :=
    Fin.lastCases (Fin.last (c+2)) (fun i => i.castSucc.castSucc.castSucc)
  have hf : Displaced c f := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [f]
    · simp [f,j.isLt]
  refine ⟨ExactFO.pure (separationSentence φ),
    Or.inl ⟨_,MacLane.BaseAxiom.separation c φ dφ,rfl⟩,?_⟩
  rw [Quote.quote_sentence,separationSentence,close_code]
  refine Eq.trans ?_ b
  exact congrArg (quantify (c+1)) (congrArg (sepOpen c) (hφ f hf))

end Inversion

section Recognition

variable (s : Sem) (extra : ℕ → Prop) (K : ℕ → List ℕ → Prop)

theorem var_fact (c n x : ℕ) :
    s.fact extra (Aux K) (deltaVar c n x) ↔ Variable c n x :=
  s.fact_other extra (Aux K) (i := 24) (xs := [c,n,x]) (by decide)

theorem delta_fact (c n x : ℕ) :
    s.fact extra (Aux K) (delta c n x) ↔ Bounded c n x :=
  s.fact_other extra (Aux K) (i := 25) (xs := [c,n,x]) (by decide)

theorem wrap_fact (n x y : ℕ) :
    s.fact extra (Aux K) (wrap n x y) ↔ quantify n x = y :=
  s.fact_other extra (Aux K) (i := 26) (xs := [n,x,y]) (by decide)

end Recognition


/-- Every allowed production of an axiom by the schema recognizer
denotes a true sentence in the selected source model. -/
theorem separation (s : Sem) (hb : ∀ φ ∈ B, s.TrueAt (quoteB φ))
    (extra : ℕ → Prop) (K : ℕ → List ℕ → Prop)
    (r : Rule) (hr : r ∈ Program.separationRules) (v : ℕ → ℕ)
    (tests : ∀ t ∈ r.tests, Expr.eval v t.1 < Expr.eval v t.2)
    (body : ∀ e ∈ r.body, s.fact extra (Aux K) (Expr.eval v e)) :
    s.fact extra (Aux K) (Expr.eval v r.head) := by
  have at0 {α : Type} {p : α → Prop} {a : α} {as : List α}
      (h : ∀ e ∈ a :: as, p e) : p a := h a (List.mem_cons.mpr (.inl rfl))
  have at1 {α : Type} {p : α → Prop} {a b : α} {as : List α}
      (h : ∀ e ∈ a :: b :: as, p e) : p b :=
    h b (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  simp only [Program.separationRules,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (var_fact s extra K (v 0) (v 1) (vr (v 2))).mpr
      (var_before (i := v 2) (by have h := at0 tests; exact h) (by have h := at1 tests; exact h))
  · exact (var_fact s extra K (v 0) (v 1) (vr (v 2+1+1))).mpr
      (var_after (i := v 2) (by have h := at0 tests; exact h) (by have h := at1 tests; exact h))
  · exact (delta_fact s extra K (v 0) (v 1) fals).mpr
      ⟨.bot,.bot,fun _ _ => rfl⟩
  · exact (delta_fact s extra K (v 0) (v 1) (eqn (v 3) (v 4))).mpr
      (bounded_eq ((var_fact s extra K (v 0) (v 1) (v 3)).mp (by have h := at0 body; exact h))
        ((var_fact s extra K (v 0) (v 1) (v 4)).mp (by have h := at1 body; exact h)))
  · exact (delta_fact s extra K (v 0) (v 1) (mem (v 3) (v 4))).mpr
      (bounded_mem ((var_fact s extra K (v 0) (v 1) (v 3)).mp (by have h := at0 body; exact h))
        ((var_fact s extra K (v 0) (v 1) (v 4)).mp (by have h := at1 body; exact h)))
  · exact (delta_fact s extra K (v 0) (v 1) (imp (v 3) (v 4))).mpr
      (bounded_imp ((delta_fact s extra K (v 0) (v 1) (v 3)).mp (by have h := at0 body; exact h))
        ((delta_fact s extra K (v 0) (v 1) (v 4)).mp (by have h := at1 body; exact h)))
  · exact (delta_fact s extra K (v 0) (v 1)
        (allF (imp (mem (vr (v 1+1+1)) (v 3)) (v 4)))).mpr
      (bounded_all ((var_fact s extra K (v 0) (v 1) (v 3)).mp (by have h := at0 body; exact h))
        ((delta_fact s extra K (v 0) (v 1+1) (v 4)).mp (by have h := at1 body; exact h)) (by have h := at0 tests; exact h))
  · exact (wrap_fact s extra K 0 (v 3) (v 3)).mpr rfl
  · exact (wrap_fact s extra K (v 1+1) (v 3) (allF (v 4))).mpr
      (congrArg allF ((wrap_fact s extra K (v 1) (v 3) (v 4)).mp (by have h := at0 body; exact h)))
  · have d := (delta_fact s extra K (v 0) (v 0+1) (v 3)).mp (by have h := at0 body; exact h)
    have w := (wrap_fact s extra K (v 0+1) (sepOpen (v 0) (v 3)) (v 4)).mp (by have h := at1 body; exact h)
    obtain ⟨φ,hφ,he⟩ := separation_source d w
    apply (s.fact_ax extra (Aux K) (v 4)).mpr
    rw [← he]
    exact hb φ hφ

end
end ProofCoding.Num.AxSound
