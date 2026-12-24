import BoffaF.PA

/-!
# Translating arithmetic to pure set theory

Each graph is defined uniformly by quantifying over sets closed under the
pertinent recursion. The formulas mention neither a chosen bound nor the
automorphism. Quantifiers over numbers are relativized to numberFormula.
-/

namespace BoffaF.Obstruction.PA
open StrictHomogeneity StrictHomogeneity.DefinableMaps
open StrictHomogeneity.CoherentTagged
open FirstOrder Language NatIn

namespace Translation

abbrev F (n : ℕ) := Fml Empty n

variable {n m : ℕ} (D : BM)
def ev (φ : F n) (v : Fin n → D) := φ.eval (MemB D) Empty.elim v

def allNat (φ : F (n+1)) : F n :=
  .all (.imp (numberFormula.rename (fun _ => Fin.last n)) φ)
def exNat (φ : F (n+1)) : F n :=
  .ex ((numberFormula.rename (fun _ => Fin.last n)).conj φ)

theorem num_snoc (v : Fin n → D) (a : D) :
    ev D (numberFormula.rename (fun _ => Fin.last n)) (Fin.snoc v a) ↔
      holdsAt D numberFormula a := by
  unfold ev holdsAt
  rw [Fml.eval_rename]
  have e : Fin.snoc v a ∘ (fun _ : Fin 1 => Fin.last n) =
      Fin.snoc Fin.elim0 a := by
    funext i
    fin_cases i
    exact Fin.snoc_last (α := fun _ => D) a v
  rw [e]

theorem eval_allNat (φ : F (n+1)) (v : Fin n → D) :
    ev D (allNat φ) v ↔ ∀ i : NatIn D, ev D φ (Fin.snoc v i.val) :=
  ⟨fun h i => h i.val ((num_snoc D v _).mpr i.property),
    fun h a ha => h ⟨a,(num_snoc D v a).mp ha⟩⟩

theorem eval_exNat (φ : F (n+1)) (v : Fin n → D) :
    ev D (exNat φ) v ↔ ∃ i : NatIn D, ev D φ (Fin.snoc v i.val) := by
  unfold ev exNat
  rw [Fml.eval_ex]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨ha,hp⟩ := (Fml.eval_conj ..).mp h
    exact ⟨⟨a,(num_snoc D v _).mp ha⟩,hp⟩
  · rintro ⟨i,h⟩
    exact ⟨_,(Fml.eval_conj ..).mpr ⟨(num_snoc D v _).mpr i.property,h⟩⟩

def emptyF : F 1 := .all ((.mem (.var 1) (.var 0) : F 2).neg)
def succF : F 2 :=
  .all ((.mem (.var 2) (.var 1) : F 3).iff'
    (((.mem (.var 2) (.var 0) : F 3).neg).imp (.equal (.var 2) (.var 0))))
def pairF : F 3 :=
  .all ((.mem (.var 3) (.var 2) : F 4).iff'
    (((.equal (.var 3) (.var 0) : F 4).neg).imp (.equal (.var 3) (.var 1))))
def entryF : F 3 :=
  .ex (.ex (.ex ((pairF.rename ![0,0,3]).conj ((pairF.rename ![0,1,4]).conj
    ((pairF.rename ![3,4,5]).conj (.mem (.var 5) (.var 2)))))))

private theorem eval_empty (i : NatIn D) :
    ev D emptyF ![i.val] ↔ (clock D).zero = i := by
  change (∀ a, ¬ MemB D a i.val) ↔ _
  constructor
  · intro h
    apply Subtype.ext
    exact (Rule.baseFacts D).ext _ _
      (fun a => ⟨fun e => (NatIn.zero a e).elim,fun e => (h a e).elim⟩)
  · rintro rfl
    exact NatIn.zero

private theorem eval_succ (i k : NatIn D) :
    ev D succF ![i.val,k.val] ↔ (clock D).next i = k := by
  classical
  rw [← NatIn.succ_eq]
  unfold ev succF
  rw [Fml.eval]
  apply forall_congr'
  intro a
  rw [Fml.eval_iff']
  change (MemB D a k.val ↔ (¬ MemB D a i.val → a = i.val)) ↔ _
  tauto

private theorem eval_pair (v : Fin 3 → D) :
    ev D pairF v ↔ pair (Rule.baseFacts D).pair (v 0) (v 1) = v 2 := by
  classical
  have eq : ev D pairF v ↔ ∀ a, MemB D a (v 2) ↔ a = v 0 ∨ a = v 1 := by
    unfold ev pairF
    rw [Fml.eval]
    apply forall_congr'
    intro a
    rw [Fml.eval_iff']
    change (MemB D a (v 2) ↔ (a ≠ v 0 → a = v 1)) ↔ _
    tauto
  rw [eq]
  constructor
  · intro h
    exact (Rule.baseFacts D).ext _ _ (fun a => (pair_mem _ _ _ _).trans (h a).symm)
  · intro e a
    rw [← e,pair_mem (Rule.baseFacts D).pair]

private theorem eval_entry (v : Fin 3 → D) :
    ev D entryF v ↔ Rule.entry (v 0) (v 1) (v 2) := by
  let h := Rule.baseFacts D
  have aux (w : Fin 3 → D) :
      pairF.eval (MemB D) Empty.elim w ↔ pair h.pair (w 0) (w 1) = w 2 := eval_pair D w
  unfold ev entryF
  simp only [Fml.eval_ex,Fml.eval_conj,Fml.eval_rename,aux]
  change (∃ a b c : D, pair h.pair (v 0) (v 0) = a ∧ pair h.pair (v 0) (v 1) = b ∧
    pair h.pair a b = c ∧ MemB D c (v 2)) ↔ _
  constructor
  · rintro ⟨a,b,c,rfl,rfl,rfl,hc⟩
    exact hc
  · exact fun hc => ⟨_,_,_,rfl,rfl,rfl,hc⟩

def runF (base : F 2) (step : F 3) : F 3 :=
  .all (.imp
    ((allNat (allNat (.imp (emptyF.rename ![4])
      (.imp (base.rename ![0,5]) (entryF.rename ![4,5,3]))))).conj
    (allNat (allNat (allNat (allNat
      (.imp (succF.rename ![4,5]) (.imp (entryF.rename ![4,6,3])
        (.imp (step.rename ![0,6,7]) (entryF.rename ![5,7,3])))))))))
    (entryF.rename ![1,2,3]))

private theorem eval_imp (φ ψ : F n) (v : Fin n → D) :
    ev D (.imp φ ψ) v ↔ (ev D φ v → ev D ψ v) := Iff.rfl
private theorem eval_all (φ : F (n+1)) (v : Fin n → D) :
    ev D (.all φ) v ↔ ∀ g, ev D φ (Fin.snoc v g) := Iff.rfl
private theorem eval_and (φ ψ : F n) (v : Fin n → D) :
    ev D (φ.conj ψ) v ↔ ev D φ v ∧ ev D ψ v := Fml.eval_conj ..
private theorem eval_rename (φ : F n) (f : Fin n → Fin m) (v : Fin m → D) :
    ev D (φ.rename f) v ↔ ev D φ (v ∘ f) := Fml.eval_rename ..

private theorem at1 (φ : F 1) (a : Fin n) (v : Fin n → D) :
    ev D (φ.rename ![a]) v ↔ ev D φ ![v a] := by
  rw [eval_rename]
  have h : v ∘ ![a] = ![v a] := by funext i; fin_cases i; rfl
  rw [h]

private theorem at2 (φ : F 2) (a b : Fin n) (v : Fin n → D) :
    ev D (φ.rename ![a,b]) v ↔ ev D φ ![v a,v b] := by
  rw [eval_rename]
  have h : v ∘ ![a,b] = ![v a,v b] := by funext i; fin_cases i <;> rfl
  rw [h]

private theorem at3 (φ : F 3) (a b c : Fin n) (v : Fin n → D) :
    ev D (φ.rename ![a,b,c]) v ↔ ev D φ ![v a,v b,v c] := by
  rw [eval_rename]
  have h : v ∘ ![a,b,c] = ![v a,v b,v c] := by funext i; fin_cases i <;> rfl
  rw [h]

theorem eval_run (A : Rule D) (base : F 2) (step : F 3)
    (hb : ∀ x y : NatIn D, ev D base ![x.val,y.val] ↔ A.start x = y)
    (hs : ∀ x y z : NatIn D, ev D step ![x.val,y.val,z.val] ↔ A.step x y = z)
    (x i y : NatIn D) : ev D (runF base step) ![x.val,i.val,y.val] ↔ A.run x i = y := by
  rw [← Rule.eval_all_graphs]
  simp only [runF,eval_all,eval_imp,eval_and,eval_allNat,at1,at2,at3,eval_entry]
  apply forall_congr'
  intro g
  apply imp_congr _ Iff.rfl
  apply and_congr
  · constructor
    · intro h
      exact h (clock D).zero (A.start x) ((eval_empty D _).mpr rfl) ((hb x _).mpr rfl)
    · intro h a b ha hb'
      have ea := (eval_empty D a).mp ha
      have eb := (hb x b).mp hb'
      change Rule.entry a.val b.val g
      rwa [← ea,← eb]
  · constructor
    · intro h k z he
      exact h k ((clock D).next k) z (A.step x z)
        ((eval_succ D _ _).mpr rfl) he ((hs x z _).mpr rfl)
    · intro h k l u w hk he hu
      have el := (eval_succ D k l).mp hk
      have ew := (hs x u w).mp hu
      change Rule.entry l.val w.val g
      rw [← el,← ew]
      exact h k u he

def plusF : F 3 := runF (.equal (.var 0) (.var 1)) (succF.rename ![1,2])
def timesF : F 3 := runF (emptyF.rename ![1]) (plusF.rename ![1,0,2])

theorem eval_plus (x i y : NatIn D) :
    ev D plusF ![x.val,i.val,y.val] ↔ (addition D).run x i = y := by
  apply eval_run
  · exact fun _ _ => ⟨Subtype.ext, congrArg Subtype.val⟩
  · intro _ u v
    rw [at2]
    exact eval_succ D u v

theorem eval_times (x i y : NatIn D) :
    ev D timesF ![x.val,i.val,y.val] ↔ (multiplication D).run x i = y := by
  apply eval_run
  · intro _ v
    rw [at1]
    exact eval_empty D v
  · intro a b c
    rw [at3]
    exact eval_plus D b a c

abbrev Expr (n : ℕ) := ∀ m : ℕ, (Fin n → Fin m) → Fin m → F m

def unaryF (t : Expr n) : Expr n := fun _ ρ k =>
  exNat ((t _ (Fin.castSucc ∘ ρ) (Fin.last _)).conj
    (succF.rename ![Fin.last _,k.castSucc]))

def binaryF (op : F 3) (t u : Expr n) : Expr n := fun m ρ k =>
  let ρ' := fun i => (ρ i).castSucc.castSucc
  let a := (Fin.last m).castSucc
  let b := Fin.last (m+1)
  exNat (exNat ((t _ ρ' a).conj ((u _ ρ' b).conj
    (op.rename ![a,b,k.castSucc.castSucc]))))

def applyFn : ∀ {l : ℕ}, Fn l → (Fin l → Expr n) → Expr n
  | _, .zero, _ => fun _ _ k => emptyF.rename ![k]
  | _, .succ, t => unaryF (t 0)
  | _, .plus, t => binaryF plusF (t 0) (t 1)
  | _, .times, t => binaryF timesF (t 0) (t 1)

def term : lang.Term (Empty ⊕ Fin n) → Expr n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => fun _ ρ k => .equal (.var (ρ i)) (.var k)
  | .func f ts => applyFn f (fun i => term (ts i))

def Works (t : Expr n) (f : (Fin n → NatIn D) → NatIn D) : Prop :=
  ∀ (m : ℕ) (ρ : Fin n → Fin m) (k : Fin m) (v : Fin m → NatIn D),
    ev D (t m ρ k) (Subtype.val ∘ v) ↔ f (v ∘ ρ) = v k

private theorem unary_works {t : Expr n} {f : (Fin n → NatIn D) → NatIn D}
    (h : Works D t f) : Works D (unaryF t) (fun v => (clock D).next (f v)) := by
  intro m ρ k v
  have hv (a : NatIn D) : Fin.snoc v a ∘ Fin.castSucc ∘ ρ = v ∘ ρ := by
    funext i; simp
  unfold Works at h
  simp only [unaryF, eval_exNat, eval_and, at2, Fin.snoc_last,
    Fin.snoc_castSucc, ← Fin.comp_snoc, h, hv, Function.comp_apply]
  constructor
  · rintro ⟨a,ha,he⟩
    exact (congrArg (clock D).next ha).trans ((eval_succ D a (v k)).mp he)
  · exact fun he => ⟨_,rfl,(eval_succ D _ _).mpr he⟩

private theorem binary_works {t u : Expr n}
    {f g : (Fin n → NatIn D) → NatIn D}
    (op : F 3) (A : Rule D)
    (spec : ∀ x i y : NatIn D, ev D op ![x.val,i.val,y.val] ↔ A.run x i = y)
    (ht : Works D t f) (hu : Works D u g) :
    Works D (binaryF op t u) (fun v => A.run (f v) (g v)) := by
  intro m ρ k v
  have hv (a b : NatIn D) : Fin.snoc (Fin.snoc v a) b ∘
      (fun i => (ρ i).castSucc.castSucc) = v ∘ ρ := by
    funext i; simp
  unfold Works at ht hu
  simp only [binaryF,eval_exNat,eval_and,at3,Fin.snoc_castSucc,Fin.snoc_last,
    ← Fin.comp_snoc,ht,hu,hv,Function.comp_apply]
  constructor
  · rintro ⟨a,b,ha,hb,he⟩
    exact (congrArg₂ A.run ha hb).trans ((spec a b (v k)).mp he)
  · exact fun he => ⟨_,_,rfl,rfl,(spec _ _ _).mpr he⟩

theorem term_works (t : lang.Term (Empty ⊕ Fin n)) :
    Works D (term t) (fun v => t.realize (Sum.elim Empty.elim v)) := by
  induction t with
  | var a =>
    cases a with
    | inl e => exact Empty.elim e
    | inr i =>
      intro m ρ k v
      exact ⟨Subtype.ext, congrArg Subtype.val⟩
  | func f ts ih =>
    cases f with
    | zero =>
      intro m ρ k v
      change ev D (emptyF.rename ![k]) _ ↔ _
      rw [at1]
      exact eval_empty D (v k)
    | succ => exact unary_works D (ih 0)
    | plus => exact binary_works D plusF (addition D) (eval_plus D) (ih 0) (ih 1)
    | times => exact binary_works D timesF (multiplication D) (eval_times D) (ih 0) (ih 1)

def formula : {n : ℕ} → lang.BoundedFormula Empty n → F n
  | _, .falsum => .bot
  | n, .equal t u => exNat ((term t _ Fin.castSucc (Fin.last n)).conj
      (term u _ Fin.castSucc (Fin.last n)))
  | _, .rel r _ => Empty.elim r
  | _, .imp φ ψ => .imp (formula φ) (formula ψ)
  | _, .all φ => allNat (formula φ)

theorem formula_iff (φ : lang.BoundedFormula Empty n) (v : Fin n → NatIn D) :
    ev D (formula φ) (Subtype.val ∘ v) ↔ φ.Realize Empty.elim v := by
  induction φ with
  | falsum => rfl
  | @equal n t u =>
    have hv (a : NatIn D) : Fin.snoc v a ∘ Fin.castSucc = v := by funext i; simp
    have ht := term_works D t
    have hu := term_works D u
    unfold Works at ht hu
    simp only [formula, eval_exNat, eval_and, ← Fin.comp_snoc, ht, hu,
      Fin.snoc_last, hv, BoundedFormula.Realize]
    exact ⟨fun ⟨_,hx,hy⟩ => hx.trans hy.symm, fun h => ⟨_,h,rfl⟩⟩
  | rel r _ => exact Empty.elim r
  | imp _ _ ih ig => exact imp_congr (ih v) (ig v)
  | all φ ih =>
    rw [formula,eval_allNat,BoundedFormula.realize_all]
    apply forall_congr'
    intro i
    rw [← Fin.comp_snoc]
    exact ih _

end Translation

def interpret (p : Predicate) : Fml Empty 1 := Translation.formula p

theorem interpret_iff (D : BM) (p : Predicate) (i : NatIn D) :
    holdsAt D (interpret p) i.val ↔ predHolds D p i := by
  have h := Translation.formula_iff D p ![i]
  have eq : Subtype.val ∘ ![i] = Fin.snoc Fin.elim0 i.val := by
    funext k; fin_cases k; rfl
  rw [eq] at h
  exact h

theorem con_interpret (D : BM) (p : Predicate) :
    D ⊨ conSentence (interpret p) ↔ NatIn D ⊨ con p := by
  rw [con_meaning,con_iff]
  exact forall_congr' fun i => not_congr (interpret_iff D p i)

theorem transport_con (nf source : Predicate)
    (h : Ground.Derivation (theory ∪ {((con nf).imp (con source)).not}) []) :
    ProvesB ((conSentence (interpret nf)).imp (conSentence (interpret source))) := by
  apply (proves_iff_models _).mpr
  intro D
  rw [Sentence.realize_imp,con_interpret,con_interpret]
  exact (Sentence.realize_imp _).mp (transport ((con nf).imp (con source)) h D)

end BoffaF.Obstruction.PA
