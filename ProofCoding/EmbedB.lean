import ProofCoding.Quote

/-!
# From B tableaux to arithmetic production rules

A branch is stored as a stack of signed ground nodes. The environment of
a formula is another stack. De Bruijn levels in the formula count from
the oldest end, so lookup at level n in an environment of size n+1 gives
the new head. The lemmas below cover every case of the original calculus,
including its freshness side condition and its bounded Separation scheme.
-/

namespace ProofCoding.Num.EmbedB
open FirstOrder Language StrictHomogeneity
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa
open BoffaF.Obstruction

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

attribute [local irreducible] ProofCoding.join

abbrev T := Ground.Terms BLang
abbrev W (n : ℕ) := Ground.Env BLang n
abbrev N := Ground.Node BLang
abbrev Context := List (Bool × N)

def tm : T → ℕ
  | .var i => vr i
  | .func f ts => match f with
    | ExactFO.Fn.named e => e.elim
    | ExactFO.Fn.shift => sh (tm (ts 0))

def loc {n} (t : BLang.Term (Empty ⊕ Fin n)) : ℕ :=
  Expr.eval (inputs 0 0) (Program.bTerm t)

def stack : {n : ℕ} → W n → ℕ
  | 0, _ => 0
  | n+1, w => join (tm (w (Fin.last n))) (stack (fun i : Fin n => w i.castSucc))

def atomCode : N → ℕ
  | .eq s t => eqG (tm s) (tm t)
  | .rel r ts => match r with
    | RelationSymbol.membership => memG (tm (ts 0)) (tm (ts 1))
  | @Ground.Node.holds _ n φ w => holds n (quoteB φ) (stack w)

def branch : Context → ℕ
  | [] => 0
  | (b,a) :: Γ => push b.toNat (atomCode a) (branch Γ)

variable {n : ℕ}

theorem stack_snoc (w : W n) (x : T) :
    stack (Fin.snoc w x) = join (tm x) (stack w) := by
  have eq : (fun i : Fin n => Fin.snoc (α := fun _ => T) w x i.castSucc) = w :=
    by funext i; simp only [Fin.snoc_castSucc]
  rw [stack,Fin.snoc_last,eq]

theorem tm_ok (s : T) : D (term (tm s)) := by
  induction s with
  | var i => exact syntax0 (i := i)
  | func f ts ih =>
    cases f with
    | named e => exact e.elim
    | shift => exact syntax1 (ih 0)

theorem loc_ok (s : BLang.Term (Empty ⊕ Fin n)) : D (localTerm n (loc s)) := by
  induction s with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact syntax2 i.isLt
  | func f ts ih =>
    cases f with
    | named e => exact e.elim
    | shift => exact syntax3 (ih 0)

theorem form_ok (p : Ground.Form BLang n) : D (form n (quoteB p)) := by
  induction p with
  | falsum => exact syntax4
  | equal x y => exact syntax5 (loc_ok x) (loc_ok y)
  | rel r ts =>
    cases r with
    | membership => exact syntax6 (loc_ok (ts 0)) (loc_ok (ts 1))
  | imp _ _ hp hq => exact syntax7 hp hq
  | all _ hp => exact syntax8 hp

theorem env_ok (w : W n) : D (env n (stack w)) := by
  induction n with
  | zero => exact syntax9
  | succ n ih => exact syntax10 (tm_ok (w (Fin.last n))) (ih (fun i => w i.castSucc))

theorem found (w : W n) (i : Fin n) :
    D (lookup n (stack w) i.val (tm (w i))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact syntax11 (n := n) (w := stack (fun k : Fin n => w k.castSucc))
        (x := tm (w (Fin.last n)))
    · exact syntax12 (y := tm (w (Fin.last n))) (ih (fun k => w k.castSucc) j) j.isLt

theorem plug_ok (w : W n) (s : BLang.Term (Empty ⊕ Fin n)) :
    D (plug n (stack w) (loc s) (tm (Ground.plug w s))) := by
  induction s with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact syntax13 (found w i)
  | func f ts ih =>
    cases f with
    | named e => exact e.elim
    | shift => exact syntax14 (ih 0)

theorem node_ok (a : N) : D (node (atomCode a)) := by
  cases a with
  | eq x y => exact syntax15 (tm_ok x) (tm_ok y)
  | rel r ts =>
    cases r with
    | membership => exact syntax16 (tm_ok (ts 0)) (tm_ok (ts 1))
  | holds φ w => exact syntax17 (env_ok w) (form_ok φ)

theorem tm_fresh (s : T) (i : ℕ) (h : i ∉ s.varFinset) : D (freshT i (tm s)) := by
  induction s with
  | var j =>
    have ne : i ≠ j := fun e => h (Finset.mem_singleton.mpr e)
    rcases lt_or_gt_of_ne ne with a | b
    · exact branch0 a
    · exact branch1 b
  | func f ts ih =>
    cases f with
    | named e => exact e.elim
    | shift =>
      apply branch2
      apply ih 0
      intro hi
      exact h (Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,hi⟩)

theorem env_fresh (w : W n) (i : ℕ) (h : ∀ a, i ∉ (w a).varFinset) :
    D (freshE i (stack w)) := by
  induction n with
  | zero => exact branch3
  | succ n ih =>
    exact branch4 (tm_fresh _ i (h (Fin.last n)))
      (ih (fun a => w a.castSucc) (fun a => h a.castSucc))

theorem node_fresh (a : N) (i : ℕ) (h : i ∉ Ground.supp a) :
    D (freshN i (atomCode a)) := by
  cases a with
  | eq x y =>
    exact branch5 (tm_fresh x i (fun e => h (Finset.mem_union.mpr (Or.inl e))))
      (tm_fresh y i (fun e => h (Finset.mem_union.mpr (Or.inr e))))
  | rel r ts =>
    cases r with
    | membership =>
      have ht (k : Fin 2) : i ∉ (ts k).varFinset :=
        fun e => h (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,e⟩)
      exact branch6 (tm_fresh _ i (ht 0)) (tm_fresh _ i (ht 1))
  | holds φ w =>
    exact branch7 (p := quoteB φ) (env_fresh w i (fun k e =>
      h (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,e⟩)))

theorem branch_fresh (Γ : Context) (i : ℕ) (h : ∀ a ∈ Γ, i ∉ Ground.supp a.2) :
    D (freshG i (branch Γ)) := by
  induction Γ with
  | nil => exact branch8
  | cons a Γ ih =>
    obtain ⟨b,x⟩ := a
    exact branch9 (b := b.toNat) (node_fresh x i (h _ List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem present {Γ : Context} {b : Bool} {a : N} (h : (b,a) ∈ Γ) :
    D (has (branch Γ) b.toNat (atomCode a)) := by
  induction Γ with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons q Γ ih =>
    rcases List.mem_cons.mp h with e | h'
    · subst q
      exact branch10 (g := branch Γ) (b := b.toNat) (a := atomCode a)
    · obtain ⟨c,x⟩ := q
      exact branch11 (x := signed c.toNat (atomCode x)) (ih h')

/-! The cut in the de Bruijn levels for an instance of Separation. -/

def Displaced (c : ℕ) (f : Fin n → Fin (n+2)) : Prop :=
  ∀ i, (f i).val = if i.val < c then i.val else i.val+2

theorem under_binder {c : ℕ} {f : Fin n → Fin (n+2)}
    (h : Displaced c f) (le : c ≤ n) : Displaced c (StrictHomogeneity.extend f) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [extend_last,Fin.val_last,if_neg (not_lt_of_ge le)]
  · simpa only [extend_castSucc,Fin.val_castSucc] using h j

theorem variable_ok {c : ℕ} {f : Fin n → Fin (n+2)} (h : Displaced c f)
    (a : Atom Empty n) : D (deltaVar c n (Quote.atom (a.rename f))) := by
  cases a with
  | constant e => exact e.elim
  | var i =>
    change D (deltaVar c n (vr (f i).val))
    rw [h i]
    split
    next hi => exact separation0 hi i.isLt
    next hi => exact separation1 (Nat.lt_succ_of_le (le_of_not_gt hi)) i.isLt

theorem guard_code (a : Atom Empty n) (f : Fin n → Fin (n+2)) :
    Quote.atom ((a.rename Fin.castSucc).rename (StrictHomogeneity.extend f)) =
    Quote.atom (a.rename f) := by
  cases a with
  | constant e => exact e.elim
  | var i => simp only [Atom.rename,Quote.atom,extend_castSucc,Fin.val_castSucc]

theorem delta_ok {c : ℕ} {p : Fml Empty n} (a : Delta0 p) (le : c ≤ n)
    (f : Fin n → Fin (n+2)) (h : Displaced c f) :
    D (delta c n (Quote.plain (p.rename f))) := by
  induction a with
  | bot => exact separation2
  | equal x y => exact separation3 (variable_ok h x) (variable_ok h y)
  | mem x y => exact separation4 (variable_ok h x) (variable_ok h y)
  | imp _ _ ip iq => exact separation5 (ip le f h) (iq le f h)
  | @ball n x p _ ih =>
    have last : Quote.atom ((Atom.var (Fin.last n) : Atom Empty (n+1)).rename
        (StrictHomogeneity.extend f)) = vr (n+1+1) := by
      simp only [Atom.rename,Quote.atom,StrictHomogeneity.extend_last,Fin.val_last]
    simp only [Fml.rename,Quote.plain]
    rw [guard_code,last]
    exact separation6 (variable_ok h x)
      (ih (Nat.le_succ_of_le le) _ (under_binder h le)) (Nat.lt_succ_of_le le)

def quantify : ℕ → ℕ → ℕ
  | 0, x => x
  | m+1, x => allF (quantify m x)

theorem quantify_comm (m x : ℕ) :
    quantify m (allF x) = allF (quantify m x) := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg allF ih

theorem close_code (p : Fml Empty n) :
    Quote.plain (closeAll p) = quantify n (Quote.plain p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [closeAll,ih]
    exact quantify_comm _ _

theorem wrap_code (p : Fml Empty n) :
    D (wrap n (Quote.plain p) (Quote.plain (closeAll p))) := by
  rw [close_code]
  suffices ∀ m x, D (wrap m x (quantify m x)) from this n _
  intro m x
  induction m with
  | zero => exact separation7
  | succ m ih => exact separation8 ih

theorem separation_ok (p : Fml Empty (n+1)) (hp : Delta0 p) :
    D (ax (Quote.plain (separationSentence p))) := by
  let f : Fin (n+1) → Fin ((n+1)+2) :=
    Fin.lastCases (Fin.last (n+2)) (fun i => i.castSucc.castSucc.castSucc)
  have hf : Displaced n f := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [f]
    · simp [f,j.isLt]
  have hx := delta_ok hp (Nat.le_succ n) f hf
  exact separation9 hx (wrap_code (separationOpen p))

theorem fixed_pure (p : Fml Empty 0)
    (hp : Program.pureSentence p ∈ Program.bFixed) : D (ax (Quote.plain p)) := by
  rw [← Quote.pure_eval (inputs 0 0) p]
  exact fixed hp

theorem source_ok {s : BLang.Sentence} (hs : s ∈ B) :
    D (ax (quoteB s)) := by
  rcases hs with ⟨φ,hφ,rfl⟩ | h
  · rw [Quote.quote_sentence]
    change MacLane.BaseAxiom φ at hφ
    cases hφ with
    | separation n p hp => exact separation_ok p hp
    | _ => apply fixed_pure; simp [Program.bFixed]
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    all_goals
      unfold quoteB
      apply fixed
      simp [Program.bFixed]

/-! Every forbidden pattern closes the corresponding numerical branch. -/

theorem at_index {k : ℕ} (u v : W k) (i : Fin k) :
    (true,Ground.Node.eq (u i) (v i)) ∈ Ground.pointwise u v :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem initial {extra : BLang.Sentence} {Γ Δ : Context}
    (h : Ground.Bad (B ∪ {extra}) Δ) (sub : Δ ⊆ Γ) :
    D (closes (quoteB extra) (branch Γ)) := by
  have seen {b : Bool} {x : N} (m : (b,x) ∈ Δ) :
      D (has (branch Γ) b.toNat (atomCode x)) := present (sub m)
  cases h with
  | source s hs =>
    have onBranch := seen List.mem_cons_self
    rcases hs with h | h
    · exact logical3 (source_ok h) onBranch
    · change s = extra at h
      subst s
      exact query0 onBranch
  | refl x =>
    exact logical4 (x := tm x) (seen List.mem_cons_self)
  | symm x y =>
    exact logical5 (x := tm x) (y := tm y)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
  | trans x y z =>
    exact logical6 (x := tm x) (y := tm y) (u := tm z)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
      (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  | func f u v =>
    cases f with
    | named e => exact e.elim
    | shift =>
      exact logical7 (x := tm (u 0)) (y := tm (v 0))
        (seen (List.mem_cons_of_mem _ (at_index u v 0)))
        (seen List.mem_cons_self)
  | rel r u v =>
    cases r with
    | membership =>
      exact logical8 (x := tm (u 0)) (y := tm (u 1)) (u := tm (v 0)) (v := tm (v 1))
        (seen List.mem_cons_self)
        (seen (List.mem_cons_of_mem _ List.mem_cons_self))
        (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (at_index u v 0))))
        (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (at_index u v 1))))
  | @bot n w =>
    exact logical9 (n := n) (w := stack w) (seen List.mem_cons_self)
  | @eq n w x y b =>
    have base := seen List.mem_cons_self
    have other := seen (List.mem_cons_of_mem _ List.mem_cons_self)
    cases b
    · exact logical11 (n := n) (w := stack w) (x := loc x) (y := loc y)
        base (plug_ok w x) (plug_ok w y) other
    · exact logical10 (n := n) (w := stack w) (x := loc x) (y := loc y)
        base (plug_ok w x) (plug_ok w y) other
  | @atom n k w r ts b =>
    cases r with
    | membership =>
      have base := seen List.mem_cons_self
      have other := seen (List.mem_cons_of_mem _ List.mem_cons_self)
      cases b
      · exact logical13 (n := n) (w := stack w) (x := loc (ts 0)) (y := loc (ts 1))
          base (plug_ok w (ts 0)) (plug_ok w (ts 1)) other
      · exact logical12 (n := n) (w := stack w) (x := loc (ts 0)) (y := loc (ts 1))
          base (plug_ok w (ts 0)) (plug_ok w (ts 1)) other
  | @mp n w p r =>
    exact logical14 (n := n) (w := stack w) (p := quoteB p) (r := quoteB r)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
      (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  | @impLeft n w p r =>
    exact logical15 (n := n) (w := stack w) (p := quoteB p) (r := quoteB r)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
  | @impRight n w p r =>
    exact logical16 (n := n) (w := stack w) (p := quoteB p) (r := quoteB r)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
  | @all n w p t =>
    have atNext := seen (List.mem_cons_of_mem _ List.mem_cons_self)
    change D (has (branch Γ) 0 (holds (n+1) (quoteB p) (stack (Fin.snoc w t)))) at atNext
    rw [stack_snoc] at atNext
    exact logical17 (n := n) (w := stack w) (p := quoteB p) (x := tm t)
      (seen List.mem_cons_self) (tm_ok t) atNext

theorem translate {extra : BLang.Sentence} {Γ : Context}
    (h : Ground.Derivation (B ∪ {extra}) Γ) :
    D (closes (quoteB extra) (branch Γ)) := by
  induction h with
  | clash hbad sub => exact initial hbad sub
  | @opposite Γ a h k =>
    exact logical0 (x := atomCode a) (present h) (present k)
  | cut a _ _ ih ig => exact logical1 (node_ok a) ih ig
  | @witness Γ a f neg hi i fresh _ ih =>
    cases a with
    | eq => cases hi
    | rel => cases hi
    | @holds n φ w =>
      cases φ with
      | all p =>
        change some (fun j : ℕ => Ground.Node.holds p (Fin.snoc w (.var j))) = some f at hi
        have e := Option.some.inj hi
        subst f
        change D (closes (quoteB extra) (push 0
          (holds (n+1) (quoteB p) (stack (Fin.snoc w (.var i)))) (branch Γ))) at ih
        rw [stack_snoc] at ih
        exact logical2 (n := n) (w := stack w) (i := i) (p := quoteB p)
          (present neg) (branch_fresh Γ i fresh) ih
      | _ => cases hi

theorem forward {extra : BLang.Sentence} (h : Ground.Derivation (B ∪ {extra}) []) :
    D (closes (quoteB extra) 0) := translate h

end ProofCoding.Num.EmbedB
