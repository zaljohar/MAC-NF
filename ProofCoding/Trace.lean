import BoffaF.PA
import BoffaF.Soundness

/-!
# Internal tables and the arithmetic check for the line rules

All codes, line numbers and parameters here range over the full arithmetic
of one ambient model. Set parameters are used only in pure bounded cuts.
The rule check is separate from checking the formulas used as axioms and
the paired sentences used as ambiguity instances.
-/

namespace BoffaF.Obstruction.PA
open FirstOrder Language StrictHomogeneity
open StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
open StrictHomogeneity.DefinableMaps

variable {D : BM} {α : Type}

/-! ## Arithmetic predicates as sets, graphs and ternary tables -/

theorem unary_exists (v : α → NatIn D) (φ : lang.BoundedFormula α 1) :
    ∃ A : D, ∀ i : NatIn D, MemB D i.val A ↔ φ.Realize v ![i] := by
  obtain ⟨R,hr,he⟩ := unary_bounded v φ
  obtain ⟨A,hA⟩ := boundedCut (Rule.baseFacts D) (NatIn.omegaSet D) R hr
  exact ⟨A,fun i => (hA i.val).trans ((and_iff_right (NatIn.mem i)).trans (he i))⟩

theorem binary_exists (v : α → NatIn D) (φ : lang.BoundedFormula α 2) :
    ∃ G : D, ∀ i j : NatIn D, ProofTrace.entry G i.val j.val ↔ φ.Realize v ![i,j] := by
  obtain ⟨R,hr,he⟩ := arithmetic_bounded v φ
  have hd : BDefRel (MemB D) (fun x y => R ![x,y]) := by
    unfold BDefRel
    apply bdef_congr hr
    intro w
    have eq : w = ![w 0,w 1] := by funext i; fin_cases i <;> rfl
    exact iff_of_eq (congrArg R eq)
  obtain ⟨G,hG⟩ := graphCode (Rule.baseFacts D) (NatIn.omegaSet D) (NatIn.omegaSet D) hd
  refine ⟨G,fun i j => (hG _ _ (NatIn.mem i) (NatIn.mem j)).trans ?_⟩
  have eq : Subtype.val ∘ ![i,j] = ![i.val,j.val] := by funext k; fin_cases k <;> rfl
  exact (iff_of_eq (congrArg R eq.symm)).trans (he ![i,j])

/-- The second coordinate of the outer graph is an ordered pair of
numbers. The same bound works for all such pairs, even nonstandard ones. -/
private theorem inner_bound (D : BM) :
    ∃ W : D, ∀ i j : NatIn D,
      MemB D (ordered (Rule.baseFacts D).pair i.val j.val) W := by
  let h := Rule.baseFacts D
  obtain ⟨V,hV⟩ := h.power (NatIn.omegaSet D)
  obtain ⟨W,hW⟩ := h.power V
  refine ⟨W,fun i j => (hW _).mpr ?_⟩
  intro a ha
  apply (hV a).mpr
  intro z hz
  rcases (pair_mem h.pair (sing h.pair i.val) (pair h.pair i.val j.val) a).mp ha with p | p
  · rw [p] at hz
    rw [(sing_mem h.pair i.val z).mp hz]
    exact NatIn.mem i
  · rw [p] at hz
    rcases (pair_mem h.pair i.val j.val z).mp hz with q | q
    · rw [q]
      exact NatIn.mem i
    · rw [q]
      exact NatIn.mem j

theorem ternary_exists (v : α → NatIn D) (φ : lang.BoundedFormula α 3) :
    ∃ G : D, ∀ i j k : NatIn D,
      ProofTrace.triple G i.val j.val k.val ↔ φ.Realize v ![i,j,k] := by
  let h := Rule.baseFacts D
  let N := NatIn.omegaSet D
  obtain ⟨R,hr,he⟩ := arithmetic_bounded v φ
  let P := fun x t => ∃ y, MemB D y N ∧ ∃ z, MemB D z N ∧
      ordered h.pair y z = t ∧ R ![x,y,z]
  have hd : BDefRel (MemB D) P := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant N) (bdef_ex (.constant N)
      (bdef_and (bdef_ordered h.pair h.ext (.var 2) (.var 3) (.var 1))
        (bdef_subst (m := 4) hr ![.var 0,.var 2,.var 3]))))
    intro w
    change (∃ y, MemB D y N ∧ ∃ z, MemB D z N ∧ ordered h.pair y z = w 1 ∧
      R (fun i => ((![.var 0,.var 2,.var 3] : Fin 3 → Atom D 4) i).eval id
        (Fin.snoc (Fin.snoc w y) z))) ↔ _
    unfold P
    apply exists_congr
    intro y
    apply and_congr_right
    intro _
    apply exists_congr
    intro z
    apply and_congr_right
    intro _
    apply and_congr_right
    intro _
    apply iff_of_eq
    apply congrArg R
    funext i
    fin_cases i <;> rfl
  obtain ⟨W,hw⟩ := inner_bound D
  obtain ⟨G,hG⟩ := graphCode h N W hd
  refine ⟨G,fun i j k => (hG _ _ (NatIn.mem i) (hw j k)).trans ?_⟩
  have eq : Subtype.val ∘ ![i,j,k] = ![i.val,j.val,k.val] := by
    funext l
    fin_cases l <;> rfl
  have e : R ![i.val,j.val,k.val] ↔ φ.Realize v ![i,j,k] :=
    (iff_of_eq (congrArg R eq.symm)).trans (he ![i,j,k])
  refine Iff.trans ?_ e
  constructor
  · rintro ⟨y,_,z,_,ep,r⟩
    have p : (y,z) = (j.val,k.val) :=
      ordered_injective h.pair (a₁ := (y,z)) (a₂ := (j.val,k.val)) ep
    have yj : y = j.val := congrArg Prod.fst p
    have zk : z = k.val := congrArg Prod.snd p
    subst y
    subst z
    exact r
  · exact fun r => ⟨j.val,NatIn.mem j,k.val,NatIn.mem k,rfl,r⟩

noncomputable def unary_table (v : α → NatIn D) (φ : lang.BoundedFormula α 1) : D :=
  Classical.choose (unary_exists v φ)

noncomputable def binary_table (v : α → NatIn D) (φ : lang.BoundedFormula α 2) : D :=
  Classical.choose (binary_exists v φ)

noncomputable def ternary_table (v : α → NatIn D) (φ : lang.BoundedFormula α 3) : D :=
  Classical.choose (ternary_exists v φ)

theorem unary_table_iff (v : α → NatIn D) (φ : lang.BoundedFormula α 1) (i : NatIn D) :
    MemB D i.val (unary_table v φ) ↔ φ.Realize v ![i] :=
  Classical.choose_spec (unary_exists v φ) i

theorem binary_table_iff (v : α → NatIn D) (φ : lang.BoundedFormula α 2) (i j : NatIn D) :
    ProofTrace.entry (binary_table v φ) i.val j.val ↔ φ.Realize v ![i,j] :=
  Classical.choose_spec (binary_exists v φ) i j

theorem ternary_table_iff (v : α → NatIn D) (φ : lang.BoundedFormula α 3) (i j k : NatIn D) :
    ProofTrace.triple (ternary_table v φ) i.val j.val k.val ↔ φ.Realize v ![i,j,k] :=
  Classical.choose_spec (ternary_exists v φ) i j k

/-! ## Arithmetic representation of the trace -/

structure Columns (α : Type) where
  line : lang.BoundedFormula α 2
  base : lang.BoundedFormula α 1
  impForm : lang.BoundedFormula α 3
  iffForm : lang.BoundedFormula α 3
  allForm : lang.BoundedFormula α 3
  instanceAt : lang.BoundedFormula α 3

namespace Columns

variable (X : Columns α) (v : α → NatIn D) (last width bot : NatIn D)

noncomputable def decode : ProofTrace D where
  last := last
  width := width
  bot := bot
  lines := binary_table v X.line
  baseSet := unary_table v X.base
  impForms := ternary_table v X.impForm
  iffForms := ternary_table v X.iffForm
  allForms := ternary_table v X.allForm
  ambiguity := ternary_table v X.instanceAt

theorem decode_line (i f : NatIn D) :
    (X.decode v last width bot).line i f ↔ X.line.Realize v ![i,f] :=
  binary_table_iff v X.line i f

theorem decode_base (f : NatIn D) :
    MemB D f.val (X.decode v last width bot).baseSet ↔ X.base.Realize v ![f] :=
  unary_table_iff v X.base f

theorem decode_impForm (a b f : NatIn D) :
    (X.decode v last width bot).impForm a b f ↔ X.impForm.Realize v ![a,b,f] :=
  ternary_table_iff v X.impForm a b f

theorem decode_iffForm (a b f : NatIn D) :
    (X.decode v last width bot).iffForm a b f ↔ X.iffForm.Realize v ![a,b,f] :=
  ternary_table_iff v X.iffForm a b f

theorem decode_allForm (i a f : NatIn D) :
    (X.decode v last width bot).allForm i a f ↔ X.allForm.Realize v ![i,a,f] :=
  ternary_table_iff v X.allForm i a f

theorem decode_instanceAt (k a b : NatIn D) :
    (X.decode v last width bot).instanceAt k a b ↔ X.instanceAt.Realize v ![k,a,b] :=
  ternary_table_iff v X.instanceAt k a b

def Local (i f : NatIn D) : Prop :=
  X.base.Realize v ![f] ∨
  (∃ k a b, k < width ∧ X.instanceAt.Realize v ![k,a,b] ∧ X.iffForm.Realize v ![a,b,f]) ∨
  (∃ j l a g, j < i ∧ l < i ∧ X.line.Realize v ![j,a] ∧ X.line.Realize v ![l,g] ∧
    X.impForm.Realize v ![a,f,g]) ∨
  (∃ j u a, j < i ∧ X.line.Realize v ![j,a] ∧ X.allForm.Realize v ![u,a,f])

def ValidRows : Prop :=
  (∀ i, i ≤ last → ∃! f, X.line.Realize v ![i,f]) ∧
  (∀ i f, i ≤ last → X.line.Realize v ![i,f] → X.Local v width i f) ∧
  X.line.Realize v ![last,bot]

theorem decode_local (i f : NatIn D) :
    (X.decode v last width bot).Justified i f ↔ X.Local v width i f := by
  simp only [ProofTrace.Justified,decode_line,decode_base,decode_instanceAt,decode_iffForm,
    decode_impForm,decode_allForm,Local] <;> rfl

theorem decode_refutation :
    (X.decode v last width bot).IsRefutation ↔ X.ValidRows v last width bot := by
  constructor
  · intro h
    refine ⟨?_,?_,(X.decode_line v last width bot last bot).mp h.conclusion⟩
    · intro i hi
      obtain ⟨f,hf,u⟩ := h.complete i hi
      exact ⟨f,(X.decode_line v last width bot i f).mp hf,
        fun g hg => u g ((X.decode_line v last width bot i g).mpr hg)⟩
    · exact fun i f hi hf => (X.decode_local v last width bot i f).mp
        (h.rule i f hi ((X.decode_line v last width bot i f).mpr hf))
  · rintro ⟨complete,rule,conclusion⟩
    refine ⟨⟨?_,?_⟩,(X.decode_line v last width bot last bot).mpr conclusion⟩
    · intro i hi
      obtain ⟨f,hf,u⟩ := complete i hi
      exact ⟨f,(X.decode_line v last width bot i f).mpr hf,
        fun g hg => u g ((X.decode_line v last width bot i g).mp hg)⟩
    · exact fun i f hi hf => (X.decode_local v last width bot i f).mpr
        (rule i f hi ((X.decode_line v last width bot i f).mp hf))

end Columns

/-! ## Defining the order in the PA signature

Induction is on bounded predicates of the original set language. In
particular we do not recurse on a supposedly standard gap. -/

namespace Columns

private def IsAbove (x : NatIn D) (u : D) : Prop :=
  MemB D x.val u ∨ x.val = u

private theorem above_def (x : NatIn D) {n : ℕ} (a : Atom D n) :
    BDef (MemB D) (fun w => IsAbove x (a.eval id w)) :=
  bdef_or (bdef_mem (.constant x.val) a) (bdef_eq (.constant x.val) a)

private theorem above_iff (x y : NatIn D) : IsAbove x y.val ↔ x ≤ y := by
  rw [le_iff_lt_or_eq,NatIn.lt_iff]
  exact or_congr Iff.rfl ⟨Subtype.ext,congrArg Subtype.val⟩

private theorem add_ge (x i : NatIn D) : x ≤ (addition D).run x i := by
  let A := addition D
  let P := fun u => ∃ y, MemB D y (NatIn.omegaSet D) ∧ A.graph x.val u y ∧ IsAbove x y
  have hd : BDef (MemB D) (fun w : Fin 1 → D => P (w 0)) := by
    apply bdef_congr (bdef_ex (.constant (NatIn.omegaSet D))
      (bdef_and (apply3 A.graphBD (.constant x.val) (.var 0) (.var 1))
        (above_def x (.var 1))))
    intro _
    rfl
  have spec (k : NatIn D) : P k.val ↔ x ≤ A.run x k := by
    constructor
    · rintro ⟨y,hy,g,a⟩
      let yy : NatIn D := ⟨y,(NatIn.mem_omega y).mp hy⟩
      rw [(A.graph_iff x k yy).mp g]
      exact (above_iff x yy).mp a
    · exact fun a => ⟨_,NatIn.mem (A.run x k),(A.graph_iff _ _ _).mpr rfl,
        (above_iff x _).mpr a⟩
  apply (spec i).mp
  refine NatIn.inductionOn P hd ((spec _).mpr ?_) ?_ i
  · rw [A.run_zero]
    exact le_rfl
  · intro k hk
    apply (spec _).mpr
    rw [A.run_next]
    exact le_trans ((spec k).mp hk) ((NatIn.clock D).advance _).le

theorem gap (x y : NatIn D) : (∃ k, (addition D).run x k = y) ↔ x ≤ y := by
  constructor
  · rintro ⟨k,rfl⟩
    exact add_ge x k
  let A := addition D
  let P := fun u => IsAbove x u → ∃ k, MemB D k (NatIn.omegaSet D) ∧ A.graph x.val k u
  have hd : BDef (MemB D) (fun w : Fin 1 → D => P (w 0)) := by
    apply bdef_congr (bdef_imp (above_def x (.var 0))
      (bdef_ex (.constant (NatIn.omegaSet D))
        (apply3 A.graphBD (.constant x.val) (.var 1) (.var 0))))
    intro _
    rfl
  have spec (i : NatIn D) : P i.val ↔ (x ≤ i → ∃ k, A.run x k = i) := by
    unfold P
    apply imp_congr (above_iff x i)
    constructor
    · rintro ⟨k,hk,g⟩
      let t : NatIn D := ⟨k,(NatIn.mem_omega k).mp hk⟩
      exact ⟨t,(A.graph_iff x t i).mp g⟩
    · rintro ⟨k,e⟩
      exact ⟨_,NatIn.mem k,(A.graph_iff _ _ _).mpr e⟩
  apply (spec y).mp
  refine NatIn.inductionOn P hd ((spec _).mpr ?_) ?_ y
  · intro h
    exact ⟨(NatIn.clock D).zero,(A.run_zero x).trans (le_antisymm h (NatIn.zero_le x))⟩
  · intro i ih
    apply (spec _).mpr
    intro h
    rcases lt_or_eq_of_le h with lt | eq
    · obtain ⟨k,e⟩ := (spec i).mp ih ((NatIn.lt_next_iff x i).mp lt)
      exact ⟨(NatIn.clock D).next k,
        (A.run_next x k).trans (congrArg (NatIn.clock D).next e)⟩
    · exact ⟨(NatIn.clock D).zero,(A.run_zero x).trans eq⟩

variable {n m : ℕ}

def leF (i j : Fin n) : lang.BoundedFormula α n :=
  .ex (.equal (plus (.var (.inr i.castSucc)) (.var (.inr (Fin.last n))))
    (.var (.inr j.castSucc)))

def ltF (i j : Fin n) : lang.BoundedFormula α n := (leF j i).not

theorem leF_iff (v : α → NatIn D) (w : Fin n → NatIn D) (i j : Fin n) :
    (leF i j).Realize v w ↔ w i ≤ w j := by
  rw [leF,BoundedFormula.realize_ex,← gap]
  apply exists_congr
  intro k
  change ((addition D).run (Fin.snoc (α := fun _ => NatIn D) w k i.castSucc)
    (Fin.snoc (α := fun _ => NatIn D) w k (Fin.last n)) =
    Fin.snoc (α := fun _ => NatIn D) w k j.castSucc) ↔ _
  rw [Fin.snoc_castSucc,Fin.snoc_last,Fin.snoc_castSucc]

theorem ltF_iff (v : α → NatIn D) (w : Fin n → NatIn D) (i j : Fin n) :
    (ltF i j).Realize v w ↔ w i < w j := by
  rw [ltF,BoundedFormula.realize_not,leF_iff,not_le]

/-! ## Capture-free placement of a column in a longer row formula -/

def liftSlots (σ : Fin m → Fin n) : Fin (m+1) → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (σ i).castSucc)

def slots : ∀ {m n : ℕ}, lang.BoundedFormula α m → (Fin m → Fin n) → lang.BoundedFormula α n
  | _, _, .falsum, _ => .falsum
  | _, _, .equal x y, σ => .equal (x.relabel (Sum.map id σ)) (y.relabel (Sum.map id σ))
  | _, _, .rel r _, _ => Empty.elim r
  | _, _, .imp p q, σ => .imp (slots p σ) (slots q σ)
  | _, _, .all p, σ => .all (slots p (liftSlots σ))

theorem slots_iff {M : Type} [lang.Structure M] (v : α → M) (w : Fin n → M)
    (p : lang.BoundedFormula α m) (σ : Fin m → Fin n) :
    (slots p σ).Realize v w ↔ p.Realize v (w ∘ σ) := by
  induction p generalizing n with
  | falsum => rfl
  | equal x y =>
    have hs : (Sum.elim v w) ∘ Sum.map id σ = Sum.elim v (w ∘ σ) := by
      funext a
      cases a <;> rfl
    simp only [slots,BoundedFormula.Realize,Term.realize_relabel,hs]
  | rel r _ => exact Empty.elim r
  | imp p q ih ig =>
    rw [slots,BoundedFormula.realize_imp,BoundedFormula.realize_imp]
    exact imp_congr (ih w σ) (ig w σ)
  | @all k p ih =>
    rw [slots,BoundedFormula.realize_all,BoundedFormula.realize_all]
    apply forall_congr'
    intro z
    rw [ih]
    have e : Fin.snoc w z ∘ liftSlots σ = Fin.snoc (w ∘ σ) z := by
      funext i
      refine Fin.lastCases ?_ (fun a => ?_) i
      · simp [liftSlots]
      · simp [liftSlots]
    rw [e]

theorem pick1 (v : α → NatIn D) (w : Fin n → NatIn D)
    (p : lang.BoundedFormula α 1) (a : Fin n) :
    (slots p ![a]).Realize v w ↔ p.Realize v ![w a] := by
  rw [slots_iff]
  have e : w ∘ ![a] = ![w a] := by funext i; fin_cases i; rfl
  rw [e]

theorem pick2 (v : α → NatIn D) (w : Fin n → NatIn D)
    (p : lang.BoundedFormula α 2) (a b : Fin n) :
    (slots p ![a,b]).Realize v w ↔ p.Realize v ![w a,w b] := by
  rw [slots_iff]
  have e : w ∘ ![a,b] = ![w a,w b] := by funext i; fin_cases i <;> rfl
  rw [e]

theorem pick3 (v : α → NatIn D) (w : Fin n → NatIn D)
    (p : lang.BoundedFormula α 3) (a b c : Fin n) :
    (slots p ![a,b,c]).Realize v w ↔ p.Realize v ![w a,w b,w c] := by
  rw [slots_iff]
  have e : w ∘ ![a,b,c] = ![w a,w b,w c] := by funext i; fin_cases i <;> rfl
  rw [e]

/-! ## One formula for all lines

The front three slots are the last line number, the length of the list
of ambiguity instances, and the distinguished falsum label. Slots 3
and 4 in the rule clauses hold the current line and formula.
-/

variable (X : Columns α) (v : α → NatIn D) (last width bot : NatIn D)

def totalF : lang.BoundedFormula α 3 :=
  .all (.imp (leF 3 0) (.ex
    ((slots X.line ![3,4]) ⊓
      (.all (.imp (slots X.line ![3,5]) (.equal (.var (.inr 5)) (.var (.inr 4))))))))

def ambiguityF : lang.BoundedFormula α 5 :=
  .ex (.ex (.ex (ltF 5 1 ⊓
    (slots X.instanceAt ![5,6,7] ⊓ slots X.iffForm ![6,7,4]))))

def mpF : lang.BoundedFormula α 5 :=
  .ex (.ex (.ex (.ex (ltF 5 3 ⊓ (ltF 6 3 ⊓
    (slots X.line ![5,7] ⊓ (slots X.line ![6,8] ⊓ slots X.impForm ![7,4,8])))))))

def generalizeF : lang.BoundedFormula α 5 :=
  .ex (.ex (.ex (ltF 5 3 ⊓ (slots X.line ![5,7] ⊓ slots X.allForm ![6,7,4]))))

def localF : lang.BoundedFormula α 5 :=
  slots X.base ![4] ⊔ (X.ambiguityF ⊔ (X.mpF ⊔ X.generalizeF))

def rulesF : lang.BoundedFormula α 3 :=
  .all (.all (.imp (leF 3 0) (.imp (slots X.line ![3,4]) X.localF)))

def code : lang.BoundedFormula α 3 :=
  X.totalF ⊓ (X.rulesF ⊓ slots X.line ![0,2])

theorem totalF_iff :
    X.totalF.Realize v ![last,width,bot] ↔
      ∀ i, i ≤ last → ∃! f, X.line.Realize v ![i,f] := by
  simp only [totalF,BoundedFormula.realize_all,BoundedFormula.realize_imp,
    BoundedFormula.realize_ex,BoundedFormula.realize_inf,leF_iff,pick2,ExistsUnique] <;> rfl

theorem localF_iff (i f : NatIn D) :
    X.localF.Realize v (Fin.snoc (Fin.snoc ![last,width,bot] i) f) ↔ X.Local v width i f := by
  simp only [localF,ambiguityF,mpF,generalizeF,BoundedFormula.realize_sup,
    BoundedFormula.realize_inf,BoundedFormula.realize_ex,ltF_iff,pick1,pick2,pick3,Local] <;> rfl

theorem rulesF_iff :
    X.rulesF.Realize v ![last,width,bot] ↔
      ∀ i f, i ≤ last → X.line.Realize v ![i,f] → X.Local v width i f := by
  simp only [rulesF,BoundedFormula.realize_all,BoundedFormula.realize_imp,leF_iff,pick2,localF_iff] <;> rfl

theorem code_iff :
    X.code.Realize v ![last,width,bot] ↔ X.ValidRows v last width bot := by
  simp only [code,BoundedFormula.realize_inf,totalF_iff,rulesF_iff,pick2,ValidRows] <;> rfl

theorem code_refutation :
    X.code.Realize v ![last,width,bot] ↔ (X.decode v last width bot).IsRefutation :=
  (X.code_iff v last width bot).trans (X.decode_refutation v last width bot).symm

end Columns
end BoffaF.Obstruction.PA
