import BoffaF.Soundness
import BoffaF.Paths

/-!
# Bounded truth recursion over all internal formula labels

Truth at label f can inspect the table at smaller labels, at any
assignment in a fixed set U. We construct a single table of the model
satisfying all these equations. The construction works even when some
of the formula trees are externally ill-founded.

The input consists of decoded syntax, atomic truth and the relation
of allowed changes of assignment. No truth values for compounds, and
no induction on externally finite formulas, are part of the input.
-/

namespace BoffaF.Obstruction.ProofTrace
open StrictHomogeneity StrictHomogeneity.MacLane
open StrictHomogeneity.DefinableMaps StrictHomogeneity.BoundedBoffa

variable {D : BM}

private theorem properties (D : BM) : BaseProperties (MemB D) := by
  obtain ⟨h, _⟩ := model_shift D
  exact h

/-- A pure bounded rule with inputs table, formula and assignment. -/
def Bounded3 (R : D → D → D → Prop) : Prop :=
  BDef (MemB D) (fun v : Fin 3 → D => R (v 0) (v 1) (v 2))

private theorem at3 {R : D → D → D → Prop} (h : Bounded3 R) {n : ℕ}
    (a b c : Atom D n) :
    BDef (MemB D) (fun v => R (a.eval id v) (b.eval id v) (c.eval id v)) := by
  unfold Bounded3 at h
  exact bdef_subst h ![a,b,c]

private theorem holdsDef {n : ℕ} (G f ρ : Atom D n) :
    BDef (MemB D) (fun v => entry (G.eval id v) (f.eval id v) (ρ.eval id v)) :=
  Iteration.entryDef (properties D) G f ρ

section Recursion

variable (U : D) (R : D → D → D → Prop)

/-- Agreement with the truth equation below the displayed bound. -/
private def initial (G n : D) : Prop :=
  ∀ f, MemB D f n → ∀ ρ, MemB D ρ U → (entry G f ρ ↔ R G f ρ)

private theorem initialDef (hr : Bounded3 R) : BDefRel (MemB D) (initial U R) := by
  unfold BDefRel
  apply bdef_congr (bdef_all (.var 1) (bdef_all (.constant U)
    (bdef_iff (holdsDef (.var 0) (.var 2) (.var 3))
      (at3 hr (.var 0) (.var 2) (.var 3)))))
  intro v
  rfl

def LowerDependent : Prop :=
  ∀ G H (i : NatIn D), (∀ f, MemB D f i.val → ∀ ρ, MemB D ρ U →
    (entry G f ρ ↔ entry H f ρ)) → ∀ ρ, MemB D ρ U → (R G i.val ρ ↔ R H i.val ρ)

/-- Two partial tables cannot first disagree at a formula whose children
are already in the common initial segment. -/
private theorem agree_initial (lower : LowerDependent U R) (G H : D)
    (i : NatIn D) (hg : initial U R G i.val) (hh : initial U R H i.val) :
    ∀ ρ, MemB D ρ U → (R G i.val ρ ↔ R H i.val ρ) := by
  let bad : D → Prop := fun x => MemB D x i.val ∧
    ¬ ∀ ρ, MemB D ρ U → (entry G x ρ ↔ entry H x ρ)
  have bd : BDef (MemB D) (fun v : Fin 1 → D => bad (v 0)) := by
    apply bdef_congr (bdef_and (bdef_mem (.var 0) (.constant i.val))
      (bdef_not (bdef_all (.constant U)
        (bdef_iff (holdsDef (.constant G) (.var 0) (.var 1))
          (holdsDef (.constant H) (.var 0) (.var 1))))))
    intro v
    rfl
  apply lower G H i
  intro f hf
  by_contra hd
  let k : NatIn D := ⟨f, NatIn.below_is_number i f hf⟩
  obtain ⟨n, ⟨hn, hnBad⟩, least⟩ := NatIn.minimum bad bd ⟨k, hf, hd⟩
  apply hnBad
  intro ρ hρ
  refine (hg _ hn _ hρ).trans (Iff.trans ?_ (hh _ hn _ hρ).symm)
  apply lower G H n _ ρ hρ
  intro x hx
  let p : NatIn D := ⟨x, NatIn.below_is_number n x hx⟩
  have hpn : p < n := hx
  have hni : n < i := hn
  by_contra hdiff
  exact not_le_of_gt hpn (least p ⟨lt_trans hpn hni, hdiff⟩)

/-- A single graph of the model solves all the bounded lower-dependent
equations. A first failing label would make this very graph a witness
correct strictly below that label. -/
theorem truth_recursion (hr : Bounded3 R) (lower : LowerDependent U R) :
    ∃ S : D, ∀ i : NatIn D, ∀ ρ, MemB D ρ U → (entry S i.val ρ ↔ R S i.val ρ) := by
  obtain ⟨V, graphs⟩ := graphCodeBound (properties D) (NatIn.omegaSet D) U
  let Q : D → D → Prop := fun f ρ =>
    ∃ G, MemB D G V ∧ initial U R G f ∧ R G f ρ
  have qd : BDefRel (MemB D) Q := by
    unfold BDefRel
    apply bdef_congr (bdef_ex (.constant V)
      (bdef_and (bdef_rel_apply (initialDef U R hr) (.var 2) (.var 0))
        (at3 hr (.var 2) (.var 0) (.var 1))))
    intro v
    rfl
  obtain ⟨S, hv, hS⟩ := graphs Q qd
  let bad : D → Prop := fun f => ¬ ∀ ρ, MemB D ρ U → (entry S f ρ ↔ R S f ρ)
  have bd : BDef (MemB D) (fun v : Fin 1 → D => bad (v 0)) := by
    apply bdef_congr (bdef_not (bdef_all (.constant U)
      (bdef_iff (holdsDef (.constant S) (.var 0) (.var 1))
        (at3 hr (.constant S) (.var 0) (.var 1)))))
    intro v
    rfl
  refine ⟨S, ?_⟩
  intro i
  by_contra hi
  obtain ⟨n, hn, least⟩ := NatIn.minimum bad bd ⟨i, hi⟩
  have prior : initial U R S n.val := by
    intro x hx
    let k : NatIn D := ⟨x, NatIn.below_is_number n x hx⟩
    by_contra hfail
    exact not_le_of_gt (show k < n from hx) (least k hfail)
  apply hn
  intro ρ hρ
  refine (hS _ _ (NatIn.mem n) hρ).trans ?_
  constructor
  · rintro ⟨G, _, hg, he⟩
    exact (agree_initial U R lower G S n hg prior ρ hρ).1 he
  · intro he
    exact ⟨S, hv, prior, he⟩

/-- The equations determine the table on the indicated product. No
restriction on unrelated entries of either coding set is needed. -/
theorem truth_unique (lower : LowerDependent U R) (G H : D)
    (hg : ∀ i : NatIn D, ∀ ρ, MemB D ρ U → (entry G i.val ρ ↔ R G i.val ρ))
    (hh : ∀ i : NatIn D, ∀ ρ, MemB D ρ U → (entry H i.val ρ ↔ R H i.val ρ))
    (i : NatIn D) (ρ : D) (hρ : MemB D ρ U) :
    entry G i.val ρ ↔ entry H i.val ρ := by
  have g : initial U R G i.val := fun f hf => hg ⟨f, NatIn.below_is_number i f hf⟩
  have h : initial U R H i.val := fun f hf => hh ⟨f, NatIn.below_is_number i f hf⟩
  exact (hg i ρ hρ).trans
    ((agree_initial U R lower G H i g h ρ hρ).trans (hh i ρ hρ).symm)

end Recursion

/-! ## The equation for the decoded fragment -/

/-- In the triple (x,(y,z)), the inner pair belongs to a member of the
outer ordered pair. This bounds the auxiliary variable in the decoder. -/
theorem tripleDef (G : D) : Bounded3 (triple G) := by
  let h := properties D
  unfold Bounded3
  apply bdef_congr (bdef_ex (.constant G)
    (bdef_ex (.var 3) (bdef_ex (.var 4)
      (bdef_and (bdef_ordered h.pair h.ext (.var 1) (.var 2) (.var 5))
        (bdef_ordered h.pair h.ext (.var 0) (.var 5) (.var 3))))))
  intro v
  let p := ordered h.pair (v 1) (v 2)
  change (∃ a, MemB D a G ∧ ∃ b, MemB D b a ∧ ∃ c, MemB D c b ∧
    p = c ∧ ordered h.pair (v 0) c = a) ↔ MemB D (ordered h.pair (v 0) p) G
  constructor
  · rintro ⟨a, ha, _, _, c, _, e, q⟩
    rw [e, q]
    exact ha
  · intro hg
    exact ⟨_, hg, pair h.pair (v 0) p,
      (pair_mem h.pair _ _ _).2 (.inr rfl), p,
      (pair_mem h.pair _ _ _).2 (.inr rfl), rfl, rfl⟩

inductive Form (D : BM) where
  | atom
  | bottom
  | imp (a b : NatIn D)
  | bicond (a b : NatIn D)
  | universal (v a : NatIn D)

variable (t : ProofTrace D) (U atoms update : D)

/-- False primitive labels need no entry in the atomic table. -/
inductive Reads (t : ProofTrace D) (atoms : D) (f : NatIn D) : Form D → Prop where
  | atom (ρ : D) (h : entry atoms f.val ρ) : Reads t atoms f .atom
  | bottom (h : f = t.bot) : Reads t atoms f .bottom
  | imp (a b : NatIn D) (h : t.impForm a b f) : Reads t atoms f (.imp a b)
  | bicond (a b : NatIn D) (h : t.iffForm a b f) : Reads t atoms f (.bicond a b)
  | universal (v a : NatIn D) (h : t.allForm v a f) : Reads t atoms f (.universal v a)

/-- Syntactic well-formedness. Only formula children must be smaller.
The variable index of a universal formula is not a child formula. -/
structure SyntaxOK : Prop where
  unique : ∀ f c d, t.Reads atoms f c → t.Reads atoms f d → c = d
  imp_lt : ∀ a b f, t.impForm a b f → a < f ∧ b < f
  iff_lt : ∀ a b f, t.iffForm a b f → a < f ∧ b < f
  all_lt : ∀ v a f, t.allForm v a f → a < f

private def equation (G f ρ : D) : Prop :=
  entry atoms f ρ ∨ ∃ a, MemB D a (NatIn.omegaSet D) ∧
    ∃ b, MemB D b (NatIn.omegaSet D) ∧
    ((triple t.impForms a b f ∧ (entry G a ρ → entry G b ρ)) ∨
     (triple t.iffForms a b f ∧ (entry G a ρ ↔ entry G b ρ)) ∨
     (triple t.allForms a b f ∧
       ∀ τ, MemB D τ U → triple update a ρ τ → entry G b τ))

private theorem equationDef : Bounded3 (t.equation U atoms update) := by
  let W := NatIn.omegaSet D
  have v : BDef (MemB D) (fun w : Fin 5 → D =>
      ∀ τ, MemB D τ U → triple update (w 3) (w 2) τ → entry (w 0) (w 4) τ) := by
    apply bdef_congr (bdef_all (.constant U)
      (bdef_imp (at3 (tripleDef update) (.var 3) (.var 2) (.var 5))
        (holdsDef (.var 0) (.var 4) (.var 5))))
    intro w
    rfl
  unfold Bounded3
  apply bdef_congr (bdef_or (holdsDef (.constant atoms) (.var 1) (.var 2))
    (bdef_ex (.constant W) (bdef_ex (.constant W)
      (bdef_or (bdef_and (at3 (tripleDef t.impForms) (.var 3) (.var 4) (.var 1))
        (bdef_imp (holdsDef (.var 0) (.var 3) (.var 2)) (holdsDef (.var 0) (.var 4) (.var 2))))
      (bdef_or (bdef_and (at3 (tripleDef t.iffForms) (.var 3) (.var 4) (.var 1))
        (bdef_iff (holdsDef (.var 0) (.var 3) (.var 2)) (holdsDef (.var 0) (.var 4) (.var 2))))
        (bdef_and (at3 (tripleDef t.allForms) (.var 3) (.var 4) (.var 1)) v))))))
  intro w
  rfl

private def value (G : D) (f : NatIn D) (ρ : D) : Form D → Prop
  | .atom => entry atoms f.val ρ
  | .bottom => False
  | .imp a b => entry G a.val ρ → entry G b.val ρ
  | .bicond a b => entry G a.val ρ ↔ entry G b.val ρ
  | .universal v a => ∀ τ, MemB D τ U → triple update v.val ρ τ → entry G a.val τ

private theorem equation_read (G : D) (f : NatIn D) (ρ : D) :
    t.equation U atoms update G f.val ρ ↔
      ∃ c, t.Reads atoms f c ∧ value U atoms update G f ρ c := by
  constructor
  · rintro (ha | ⟨x, hx, y, hy, h⟩)
    · exact ⟨.atom, .atom ρ ha, ha⟩
    · let a : NatIn D := ⟨x, (NatIn.mem_omega x).1 hx⟩
      let b : NatIn D := ⟨y, (NatIn.mem_omega y).1 hy⟩
      rcases h with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩
      · exact ⟨.imp a b, .imp a b hs, hv⟩
      · exact ⟨.bicond a b, .bicond a b hs, hv⟩
      · exact ⟨.universal a b, .universal a b hs, hv⟩
  · rintro ⟨c, hc, hv⟩
    cases hc with
    | atom => exact .inl hv
    | bottom => exact False.elim hv
    | imp a b hs => exact .inr ⟨_, NatIn.mem a, _, NatIn.mem b, .inl ⟨hs, hv⟩⟩
    | bicond a b hs => exact .inr ⟨_, NatIn.mem a, _, NatIn.mem b, .inr (.inl ⟨hs, hv⟩)⟩
    | universal v a hs => exact .inr ⟨_, NatIn.mem v, _, NatIn.mem a, .inr (.inr ⟨hs, hv⟩)⟩

private theorem equationLower (h : t.SyntaxOK atoms) :
    LowerDependent U (t.equation U atoms update) := by
  intro G H i prev ρ hρ
  rw [equation_read, equation_read]
  apply exists_congr
  intro c
  apply and_congr_right
  intro hc
  cases hc with
  | atom => exact Iff.rfl
  | bottom => exact Iff.rfl
  | imp a b hs =>
    obtain ⟨ha, hb⟩ := h.imp_lt a b i hs
    exact imp_congr (prev _ ha _ hρ) (prev _ hb _ hρ)
  | bicond a b hs =>
    obtain ⟨ha, hb⟩ := h.iff_lt a b i hs
    exact iff_congr (prev _ ha _ hρ) (prev _ hb _ hρ)
  | universal v a hs =>
    have ha := h.all_lt v a i hs
    exact ⟨fun g τ hτ hu => (prev _ ha _ hτ).1 (g τ hτ hu),
      fun g τ hτ hu => (prev _ ha _ hτ).2 (g τ hτ hu)⟩

/-- The graph sat is an object of the model. Every constructor clause
below is a consequence of bounded truth recursion. -/
structure TruthTable where
  sat : D
  atomic : ∀ f : NatIn D, (∀ a b, ¬ t.impForm a b f) →
    (∀ a b, ¬ t.iffForm a b f) → (∀ v a, ¬ t.allForm v a f) →
    ∀ ρ, MemB D ρ U → (entry sat f.val ρ ↔ entry atoms f.val ρ)
  bottom : ∀ ρ, MemB D ρ U → ¬ entry sat t.bot.val ρ
  implication : ∀ a b f, t.impForm a b f → ∀ ρ, MemB D ρ U →
    (entry sat f.val ρ ↔ (entry sat a.val ρ → entry sat b.val ρ))
  biconditional : ∀ a b f, t.iffForm a b f → ∀ ρ, MemB D ρ U →
    (entry sat f.val ρ ↔ (entry sat a.val ρ ↔ entry sat b.val ρ))
  universal : ∀ v a f, t.allForm v a f → ∀ ρ, MemB D ρ U →
    (entry sat f.val ρ ↔ ∀ τ, MemB D τ U → triple update v.val ρ τ → entry sat a.val τ)

variable {t}

private theorem table_exists (h : t.SyntaxOK atoms) :
    Nonempty (t.TruthTable U atoms update) := by
  obtain ⟨G, hg⟩ := truth_recursion U (t.equation U atoms update)
    (equationDef t U atoms update) (equationLower t U atoms update h)
  have clause (f : NatIn D) (c : Form D) (hc : t.Reads atoms f c)
      (ρ : D) (hρ : MemB D ρ U) :
      entry G f.val ρ ↔ value U atoms update G f ρ c := by
    refine ((hg f ρ hρ).trans (equation_read t U atoms update G f ρ)).trans ?_
    constructor
    · rintro ⟨d, hd, hv⟩
      exact h.unique f d c hd hc ▸ hv
    · intro hv
      exact ⟨c, hc, hv⟩
  refine ⟨⟨G, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro f hi hb hu ρ hρ
    refine ((hg f ρ hρ).trans (equation_read t U atoms update G f ρ)).trans ?_
    constructor
    · rintro ⟨c, hc, hv⟩
      cases hc with
      | atom => exact hv
      | bottom => exact False.elim hv
      | imp a b hs => exact False.elim (hi a b hs)
      | bicond a b hs => exact False.elim (hb a b hs)
      | universal v a hs => exact False.elim (hu v a hs)
    · intro hv
      exact ⟨.atom, .atom ρ hv, hv⟩
  · exact fun ρ hρ => (clause t.bot .bottom (.bottom rfl) ρ hρ).1
  · exact fun a b f hf => clause f (.imp a b) (.imp a b hf)
  · exact fun a b f hf => clause f (.bicond a b) (.bicond a b hf)
  · exact fun v a f hf => clause f (.universal v a) (.universal v a hf)

/-- No valuation of a compound formula is an input to the construction. -/
noncomputable def buildTable (h : t.SyntaxOK atoms) : t.TruthTable U atoms update :=
  Classical.choice (table_exists U atoms update h)

variable {U atoms update}

/-- After the truth recursion the remaining semantic obligations concern
the domain, the validity of the base axioms and the two sentence readouts. -/
def TruthTable.realize (T : t.TruthTable U atoms update) {left right : NatIn D → Prop}
    (inhabited : ∃ ρ, MemB D ρ U)
    (axiomsTrue : ∀ f : NatIn D, MemB D f.val t.baseSet → Valid U T.sat f.val)
    (readLeft : ∀ k a b, k < t.width → t.instanceAt k a b →
      ∀ ρ, MemB D ρ U → (entry T.sat a.val ρ ↔ left k))
    (readRight : ∀ k a b, k < t.width → t.instanceAt k a b →
      ∀ ρ, MemB D ρ U → (entry T.sat b.val ρ ↔ right k)) : t.Realization left right where
  domain := U
  sat := T.sat
  update := update
  inhabited := inhabited
  bottom := T.bottom
  axiomTruth := axiomsTrue
  implication := T.implication
  biconditional := T.biconditional
  universal := T.universal
  readLeft := readLeft
  readRight := readRight

end BoffaF.Obstruction.ProofTrace
