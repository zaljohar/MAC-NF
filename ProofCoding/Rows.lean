import ProofCoding.Beta
import ProofCoding.Trace
import BoffaF.Diagonal

/-!
# Gödel β coding of the line structure of typed certificates

This single predicate checks the table of lines, uniqueness, justifications,
and the concluding bottom label. The tables also specify which labels are
being claimed as base axioms and as ambiguity pairs. Validating the formula
syntax and those claims is separate from the line check.

The entry at address zero gives an exclusive upper bound. No address at
or above this cutoff contributes to a table. Without that bound the
unspecified tail of the Chinese remainder encoding could add bogus entries.
-/

namespace BoffaF.Obstruction.PA.Rows
open FirstOrder Language Naming

variable {α : Type} {n : ℕ} {D : BM}

abbrev T (α : Type) (n : ℕ) := lang.Term (α ⊕ Fin n)
abbrev F (α : Type) (n : ℕ) := lang.BoundedFormula α n

def wk (t : T α n) : T α (n+1) := t.relabel (Sum.map id Fin.castSucc)

theorem wk_val {M : Type} [lang.Structure M] (v : α → M) (w : Fin n → M) (y : M) (t : T α n) :
    (wk t).realize (Sum.elim v (Fin.snoc w y)) = t.realize (Sum.elim v w) := by
  rw [wk,Term.realize_relabel]
  have e : Sum.elim v (Fin.snoc w y) ∘ Sum.map id Fin.castSucc = Sum.elim v w := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => simp
  rw [e]

def varT (i : Fin n) : T α n := .var (.inr i)

theorem var_val {M : Type} [lang.Structure M] (v : α → M) (w : Fin n → M) (i : Fin n) :
    (varT i).realize (Sum.elim v w) = w i := rfl

def leT (x y : T α n) : F α n :=
  .ex ((plus (wk x) (varT (Fin.last n))).bdEqual (wk y))

private theorem realize_plus {β : Type} (w : β → ℕ) (x y : lang.Term β) :
    (plus x y).realize w = x.realize w + y.realize w := rfl

private theorem realize_times {β : Type} (w : β → ℕ) (x y : lang.Term β) :
    (times x y).realize w = x.realize w * y.realize w := rfl

theorem leT_nat (v : α → ℕ) (w : Fin n → ℕ) (x y : T α n) :
    (leT x y).Realize v w ↔ x.realize (Sum.elim v w) ≤ y.realize (Sum.elim v w) := by
  simp only [leT,BoundedFormula.realize_ex,BoundedFormula.realize_bdEqual,realize_plus,
    wk_val,var_val,Fin.snoc_last]
  constructor
  · rintro ⟨i,h⟩
    exact h ▸ Nat.le_add_right _ i
  · intro h
    exact ⟨_,Nat.add_sub_of_le h⟩

theorem leT_model (v : α → NatIn D) (w : Fin n → NatIn D) (x y : T α n) :
    (leT x y).Realize v w ↔ x.realize (Sum.elim v w) ≤ y.realize (Sum.elim v w) := by
  rw [leT,BoundedFormula.realize_ex,← Columns.gap]
  apply exists_congr
  intro k
  rw [BoundedFormula.realize_bdEqual]
  change ((addition D).run ((wk x).realize (Sum.elim v (Fin.snoc w k)))
    (Fin.snoc (α := fun _ => NatIn D) w k (Fin.last n)) = (wk y).realize (Sum.elim v (Fin.snoc w k))) ↔ _
  rw [wk_val,wk_val,Fin.snoc_last]

/-- The polynomial is positive even at (0,0). Zero is reserved for the
length field. -/
def pair (x y : ℕ) : ℕ := (x + y) * (x + y) + x + 1

def pairT {β : Type} (x y : lang.Term β) : lang.Term β :=
  plus (plus (times (plus x y) (plus x y)) x) (num 1)

theorem pair_val {β : Type} (w : β → ℕ) (x y : lang.Term β) :
    (pairT x y).realize w = pair (x.realize w) (y.realize w) := by
  simp only [pairT,pair,realize_plus,realize_times,num_nat]

theorem pair_pos (x y : ℕ) : 0 < pair x y := Nat.zero_lt_succ _

private theorem pair_lt_sum {x y u v : ℕ} (h : x + y < u + v) : pair x y < pair u v := by
  have h' : x + y + 1 ≤ u + v := h
  have sq := Nat.mul_le_mul h' h'
  unfold pair
  nlinarith

theorem pair_eq {x y u v : ℕ} : pair x y = pair u v ↔ x = u ∧ y = v := by
  constructor
  · intro e
    have eq : x + y = u + v := le_antisymm
      (le_of_not_gt fun h => (pair_lt_sum h).ne e.symm)
      (le_of_not_gt fun h => (pair_lt_sum h).ne e)
    unfold pair at e
    rw [eq] at e
    omega
  · rintro ⟨rfl,rfl⟩
    rfl

/-- The quotient and remainder are bounded by the dividend. -/
def betaF (a b i r : T α n) : F α n :=
  let d := plus (num 1) (times (plus i (num 1)) b)
  let q : T α (n+1) := varT (Fin.last n)
  leT r a ⊓ (.ex (leT q (wk a) ⊓
    (((wk a).bdEqual (plus (times q (wk d)) (wk r))) ⊓ (leT (wk d) (wk r)).not)))

theorem betaF_nat (v : α → ℕ) (w : Fin n → ℕ) (a b i r : T α n) :
    (betaF a b i r).Realize v w ↔
      ProofCoding.beta (a.realize (Sum.elim v w)) (b.realize (Sum.elim v w))
        (i.realize (Sum.elim v w)) = r.realize (Sum.elim v w) := by
  simp only [betaF,BoundedFormula.realize_inf,BoundedFormula.realize_ex,
    BoundedFormula.realize_not,BoundedFormula.realize_bdEqual,leT_nat,
    not_le,realize_plus,realize_times,wk_val,var_val,Fin.snoc_last,num_nat]
  exact (ProofCoding.beta_iff_bounds _ _ _ _).symm

def left : T (Fin 2) n := .var (.inl 0)
def right : T (Fin 2) n := .var (.inl 1)

def hit (i : T (Fin 2) n) : F (Fin 2) n :=
  let N : T (Fin 2) (n+1) := varT (Fin.last n)
  .ex (betaF left right (num 0) N ⊓
    ((leT N (wk i)).not ⊓ betaF left right (wk i) (num 1)))

def bit (a b i : ℕ) : Prop :=
  i < ProofCoding.beta a b 0 ∧ ProofCoding.beta a b i = 1

theorem hit_nat (a b : ℕ) (w : Fin n → ℕ) (i : T (Fin 2) n) :
    (hit i).Realize ![a,b] w ↔ bit a b (i.realize (Sum.elim ![a,b] w)) := by
  simp only [hit,BoundedFormula.realize_ex,BoundedFormula.realize_inf,
    BoundedFormula.realize_not,betaF_nat,leT_nat,not_le,var_val,Fin.snoc_last,wk_val,num_nat]
  change (∃ N, ProofCoding.beta a b 0 = N ∧ i.realize (Sum.elim ![a,b] w) < N ∧
    ProofCoding.beta a b (i.realize (Sum.elim ![a,b] w)) = 1) ↔ _
  constructor
  · rintro ⟨_,rfl,h⟩
    exact h
  · exact fun h => ⟨_,rfl,h⟩

def col1 (tag : ℕ) : F (Fin 2) 1 := hit (pairT (num tag) (varT 0))
def col2 (tag : ℕ) : F (Fin 2) 2 := hit (pairT (num tag) (pairT (varT 0) (varT 1)))
def col3 (tag : ℕ) : F (Fin 2) 3 :=
  hit (pairT (num tag) (pairT (varT 0) (pairT (varT 1) (varT 2))))

theorem col1_nat (a b tag i : ℕ) :
    (col1 tag).Realize ![a,b] ![i] ↔ bit a b (pair tag i) := by
  simp only [col1,hit_nat,pair_val,num_nat,var_val] <;> rfl

theorem col2_nat (a b tag i j : ℕ) :
    (col2 tag).Realize ![a,b] ![i,j] ↔ bit a b (pair tag (pair i j)) := by
  simp only [col2,hit_nat,pair_val,num_nat,var_val] <;> rfl

theorem col3_nat (a b tag i j k : ℕ) :
    (col3 tag).Realize ![a,b] ![i,j,k] ↔ bit a b (pair tag (pair i (pair j k))) := by
  simp only [col3,hit_nat,pair_val,num_nat,var_val] <;> rfl

def columns : Columns (Fin 2) :=
  ⟨col2 0,col1 1,col3 2,col3 3,col3 4,col3 5⟩

/-- An arbitrary finite set of positive addresses can be represented
exactly on the entire standard number line. -/
theorem store (S : Finset ℕ) :
    ∃ a b, ∀ i, 0 < i → (bit a b i ↔ i ∈ S) := by
  let N := S.sup id + 1
  let f := fun i : ℕ => if i = 0 then N else if i ∈ S then 1 else 0
  obtain ⟨a,b,h⟩ := ProofCoding.beta_exists f N
  have h0 : ProofCoding.beta a b 0 = N := by
    rw [h 0 (Nat.zero_lt_succ _)]
    simp [f]
  refine ⟨a,b,fun i hi => ?_⟩
  rw [bit,h0]
  constructor
  · rintro ⟨l,r⟩
    rw [h i l] at r
    by_contra no
    simp [f,hi.ne',no] at r
  · intro mem
    have lt : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) mem)
    refine ⟨lt,?_⟩
    rw [h i lt]
    simp [f,hi.ne',mem]

/-! ## Arithmetical closure and translation in the ambient model -/

/-- Slot order is a, b, last, width, bottom. -/
def raw : F Empty 5 :=
  BoundedFormula.relabel (Sum.inr : Fin 2 → Empty ⊕ Fin 2) columns.code

def ClosedRows : lang.Sentence := raw.ex.ex.ex.ex.ex

theorem raw_iff (w : Fin 5 → NatIn D) :
    raw.Realize Empty.elim w ↔
      (columns.decode ![w 0,w 1] (w 2) (w 3) (w 4)).IsRefutation := by
  rw [raw,BoundedFormula.realize_relabel]
  have ev : (Sum.elim (Empty.elim : Empty → NatIn D) (w ∘ Fin.castAdd 3)) ∘
      (Sum.inr : Fin 2 → Empty ⊕ Fin 2) = ![w 0,w 1] := by
    funext i
    fin_cases i <;> rfl
  have ew : w ∘ Fin.natAdd 2 = ![w 2,w 3,w 4] := by
    funext i
    fin_cases i <;> rfl
  rw [ev,ew]
  exact columns.code_refutation _ _ _ _

theorem ClosedRows_iff (D : BM) :
    NatIn D ⊨ ClosedRows ↔ ∃ a b last width bot : NatIn D,
      (columns.decode ![a,b] last width bot).IsRefutation := by
  unfold ClosedRows Sentence.Realize Formula.Realize
  have e : (default : Empty → NatIn D) = Empty.elim := Subsingleton.elim _ _
  rw [e]
  simp only [BoundedFormula.realize_ex,raw_iff] <;> rfl

def packT {β : Type} (a b last width bot : lang.Term β) : lang.Term β :=
  pairT a (pairT b (pairT last (pairT width bot)))

def packedTerm : lang.Term (Fin 5) :=
  packT (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)

/-- Evaluate the arithmetic term for the tuple in any arithmetic structure. -/
def pack {M : Type} [lang.Structure M] (a b last width bot : M) : M :=
  packedTerm.realize ![a,b,last,width,bot]

theorem pack_nat (a b last width bot : ℕ) :
    pack a b last width bot = pair a (pair b (pair last (pair width bot))) := by
  simp only [pack,packedTerm,packT,pair_val] <;> rfl

theorem pack_nat_injective {a b l w f a' b' l' w' f' : ℕ} :
    pack a b l w f = pack a' b' l' w' f' ↔
    a = a' ∧ b = b' ∧ l = l' ∧ w = w' ∧ f = f' := by
  simp only [pack_nat,pair_eq]

def packet : F Empty 6 :=
  ((varT 0).bdEqual (packedTerm.relabel (fun i => Sum.inr i.succ))) ⊓
    Columns.slots raw ![1,2,3,4,5]

def packed : Predicate := packet.ex.ex.ex.ex.ex

theorem packet_iff (w : Fin 6 → NatIn D) :
    packet.Realize Empty.elim w ↔
      w 0 = pack (w 1) (w 2) (w 3) (w 4) (w 5) ∧
      (columns.decode ![w 1,w 2] (w 3) (w 4) (w 5)).IsRefutation := by
  rw [packet,BoundedFormula.realize_inf,BoundedFormula.realize_bdEqual,Term.realize_relabel,
    Columns.slots_iff,raw_iff]
  have ep : Sum.elim (Empty.elim : Empty → NatIn D) w ∘ (fun i : Fin 5 => Sum.inr i.succ) =
      ![w 1,w 2,w 3,w 4,w 5] := by
    funext i
    fin_cases i <;> rfl
  rw [ep] <;> rfl

theorem packed_iff (p : NatIn D) :
    predHolds D packed p ↔ ∃ a b last width bot : NatIn D,
      p = pack a b last width bot ∧
      (columns.decode ![a,b] last width bot).IsRefutation := by
  simp only [predHolds,packed,BoundedFormula.realize_ex,packet_iff] <;> rfl

theorem packed_exists (D : BM) :
    (∃ p : NatIn D, predHolds D packed p) ↔ NatIn D ⊨ ClosedRows := by
  rw [ClosedRows_iff]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨a,b,l,w,f,_,h⟩ := (packed_iff p).mp hp
    exact ⟨a,b,l,w,f,h⟩
  · rintro ⟨a,b,l,w,f,h⟩
    exact ⟨pack a b l w f,(packed_iff _).mpr ⟨a,b,l,w,f,rfl,h⟩⟩

structure Header (D : BM) where
  a : NatIn D
  b : NatIn D
  last : NatIn D
  width : NatIn D
  bot : NatIn D

noncomputable def Header.trace (h : Header D) : ProofTrace D :=
  columns.decode ![h.a,h.b] h.last h.width h.bot

noncomputable def Header.number (h : Header D) : NatIn D :=
  pack h.a h.b h.last h.width h.bot

theorem unpack (p : NatIn D) :
    predHolds D packed p ↔ ∃ h : Header D, p = h.number ∧ h.trace.IsRefutation := by
  rw [packed_iff]
  constructor
  · rintro ⟨a,b,l,w,f,e,t⟩
    exact ⟨⟨a,b,l,w,f⟩,e,t⟩
  · rintro ⟨h,e,t⟩
    exact ⟨h.a,h.b,h.last,h.width,h.bot,e,t⟩

/-! ## Choosing the five coordinates without standardness

Least witnesses are taken for whole arithmetic formulas with their
already chosen prefix held constant. This avoids assuming unique decoding
of polynomial tuples in a nonstandard structure.
-/

open StrictHomogeneity StrictHomogeneity.BoundedBoffa

private theorem final_slot (w : Fin n → NatIn D) (φ : F Empty (n+1)) :
    ∃ P : D → Prop, BDef (MemB D) (fun u : Fin 1 → D => P (u 0)) ∧
      ∀ x : NatIn D, P x.val ↔ φ.Realize Empty.elim (Fin.snoc w x) := by
  obtain ⟨R,bd,eval⟩ := arithmetic_bounded (D := D) Empty.elim φ
  let P := fun y => R (Fin.snoc (Subtype.val ∘ w) y)
  let args : Fin (n+1) → Atom D 1 :=
    Fin.snoc (fun i : Fin n => Atom.constant (w i).val) (Atom.var 0)
  refine ⟨P,?_,?_⟩
  · apply bdef_congr (bdef_subst bd args)
    intro u
    unfold P
    apply iff_of_eq
    apply congrArg R
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [args,Fin.snoc_last,Atom.eval]
    · simp only [args,Fin.snoc_castSucc,Atom.eval,Function.comp_apply,id_eq]
  · intro x
    have m := eval (Fin.snoc w x)
    rw [Fin.comp_snoc] at m
    exact m

def Stable (p : NatIn D) (w : Fin n → NatIn D) : Prop :=
  ∀ (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y),
    (NatIn.shift D j hj).act p = p → (NatIn.shift D j hj).act ∘ w = w

/-- Select the least accepted extension. Every automorphism fixing
the given number fixes this new prefix as a tuple. -/
theorem stable_snoc (p : NatIn D) (w : Fin n → NatIn D) (st : Stable p w)
    (φ : F Empty (n+1)) (hs : φ.ex.Realize Empty.elim w) :
    ∃ x, φ.Realize Empty.elim (Fin.snoc w x) ∧ Stable p (Fin.snoc w x) := by
  obtain ⟨P,bd,ev⟩ := final_slot w φ
  obtain ⟨x,hx⟩ := BoundedFormula.realize_ex.mp hs
  obtain ⟨m,hm⟩ := NatIn.minimum P bd ⟨x,(ev x).mpr hx⟩
  have first : First (fun y => φ.Realize Empty.elim (Fin.snoc w y)) m :=
    ⟨(ev m).mp hm.1,fun y hy => hm.2 y ((ev y).mpr hy)⟩
  refine ⟨m,first.1,?_⟩
  intro j hj fixed
  let J := NatIn.shift D j hj
  have eq := st j hj fixed
  have inv (x : NatIn D) :
      φ.Realize Empty.elim (Fin.snoc w (J.act x)) ↔ φ.Realize Empty.elim (Fin.snoc w x) := by
    have g := arithmetic_auto D j hj φ (Fin.snoc w x)
    rw [Fin.comp_snoc,eq] at g
    exact g
  have meq : (NatIn.shift D j hj).act m = m :=
    first_fixed J (P := fun y => φ.Realize Empty.elim (Fin.snoc w y)) inv first
  rw [Fin.comp_snoc,eq,meq]

def Header.Fixed (h : Header D) (u : NatIn D → NatIn D) : Prop :=
  u h.a = h.a ∧ u h.b = h.b ∧ u h.last = h.last ∧ u h.width = h.width ∧ u h.bot = h.bot

def InvariantHeader (p : NatIn D) (h : Header D) : Prop :=
  ∀ (j : D ≃ D) (hj : ∀ x y, MemB D (j x) (j y) ↔ MemB D x y),
    (NatIn.shift D j hj).act p = p → h.Fixed (NatIn.shift D j hj).act

theorem canonical_header (p : NatIn D) (hp : predHolds D packed p) :
    ∃ h : Header D, (p = h.number ∧ h.trace.IsRefutation) ∧ InvariantHeader p h := by
  have st : Stable p ![p] := by
    intro j hj fix
    funext i
    fin_cases i
    exact fix
  obtain ⟨a,ha,sa⟩ := stable_snoc p ![p] st packet.ex.ex.ex.ex hp
  obtain ⟨b,hb,sb⟩ := stable_snoc p _ sa packet.ex.ex.ex ha
  obtain ⟨l,hl,sl⟩ := stable_snoc p _ sb packet.ex.ex hb
  obtain ⟨w,hw,sw⟩ := stable_snoc p _ sl packet.ex hl
  obtain ⟨f,hf,sf⟩ := stable_snoc p _ sw packet hw
  refine ⟨⟨a,b,l,w,f⟩,(packet_iff _).mp hf,?_⟩
  intro j hj fixed
  have coords := sf j hj fixed
  exact ⟨congrFun coords 1,congrFun coords 2,congrFun coords 3,
    congrFun coords 4,congrFun coords 5⟩

/-- Total selection. The default header is never used on an accepted code. -/
noncomputable def header (D : BM) (p : NatIn D) : Header D := by
  classical
  exact if hp : predHolds D packed p then Classical.choose (canonical_header p hp)
    else ⟨p,p,p,p,p⟩

noncomputable def decode (D : BM) (p : NatIn D) : ProofTrace D := (header D p).trace

theorem header_spec (D : BM) (p : NatIn D) (hp : predHolds D packed p) :
    p = (header D p).number ∧ (header D p).trace.IsRefutation := by
  classical
  unfold header
  rw [dif_pos hp]
  exact (Classical.choose_spec (canonical_header p hp)).1

theorem header_fixed (D : BM) (p : NatIn D) (hp : predHolds D packed p) :
    InvariantHeader p (header D p) := by
  classical
  unfold header
  rw [dif_pos hp]
  exact (Classical.choose_spec (canonical_header p hp)).2

theorem decode_ok (D : BM) (p : NatIn D) :
    predHolds D packed p → (decode D p).IsRefutation :=
  fun hp => (header_spec D p hp).2

end BoffaF.Obstruction.PA.Rows
