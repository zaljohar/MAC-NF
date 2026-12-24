import ProofCoding.Horn
import BoffaF.Syntax
import BoffaF.OriginalNF

/-!
# Two finite programs for the signed ground tableau

A program issues facts about codes of terms, syntax trees, substitutions,
branches and their closures. A derivation of a fact is a finite list of
local rule applications. Each body premise has to occur at an earlier
position. The arithmetic interpreter in Horn uses Gödel's beta function.

The two languages each have one binary predicate. The source also has
one unary function. Terms use de Bruijn levels in a formula and parameter
numbers in a ground environment. An environment grows at the front, so
the last bound variable has the first entry.

The PA query on the source side uses the existing Naming.code numbering.
The two auxiliary arithmetic arguments name an open formula and a numeral.
The output is the assertion that the source together with the negation
of that instance has a refutation.
-/

namespace ProofCoding.Program
open FirstOrder Language StrictHomogeneity
open BoffaF.Obstruction
open BoffaF.Obstruction.PA

abbrev E := ProofCoding.Expr
abbrev R := ProofCoding.Rule
def q (i : ℕ) : E := .var i
def k (i : ℕ) : E := .lit i
def inc (x : E) : E := .add x (k 1)
def tup (xs : List E) : E := xs.foldr Expr.pair (k 0)
def tag (id : ℕ) (xs : List E) : E := .pair (k id) (tup xs)
def rule (head : E) (premises : List E := []) (guards : List (E × E) := []) : R :=
  ⟨head,premises,guards⟩

/- Object syntax. Zero is reserved for the empty list. -/
def vr (i : E) := tag 0 [i]
def sh (t : E) := tag 1 [t]
def fals := tag 2 []
def eqn (t u : E) := tag 3 [t,u]
def mem (t u : E) := tag 4 [t,u]
def imp (p r : E) := tag 5 [p,r]
def allF (p : E) := tag 6 [p]
def neg (p : E) := imp p fals
def andF (p r : E) := neg (imp p (neg r))
def iffF (p r : E) := andF (imp p r) (imp r p)
def exF (p : E) := neg (allF (neg p))

/- Ground nodes. -/
def eqG (t u : E) := tag 7 [t,u]
def memG (t u : E) := tag 8 [t,u]
def holds (n p w : E) := tag 9 [n,p,w]
def signed (b a : E) : E := .pair b a
def push (b a g : E) : E := .pair (signed b a) g
def entry (p : E) := holds (k 0) p (k 0)

/- Predicates for the production rules. -/
def term (t : E) := tag 10 [t]
def localTerm (n t : E) := tag 11 [n,t]
def form (n p : E) := tag 12 [n,p]
def env (n w : E) := tag 13 [n,w]
def lookup (n w i x : E) := tag 14 [n,w,i,x]
def plug (n w t x : E) := tag 15 [n,w,t,x]
def node (a : E) := tag 16 [a]
def freshT (i t : E) := tag 17 [i,t]
def freshE (i w : E) := tag 18 [i,w]
def freshN (i a : E) := tag 19 [i,a]
def freshG (i g : E) := tag 20 [i,g]
def has (g b a : E) := tag 21 [g,b,a]
def ax (s : E) := tag 22 [s]
def closes (extra g : E) := tag 23 [extra,g]
def deltaVar (cut n x : E) := tag 24 [cut,n,x]
def delta (cut n p : E) := tag 25 [cut,n,p]
def wrap (n p r : E) := tag 26 [n,p,r]
def unpack (x a b : E) := tag 27 [x,a,b]
def graphT (m x i p : E) := tag 28 [m,x,i,p]
def graphF (m x p : E) := tag 29 [m,x,p]
def numeral (i t : E) := tag 30 [i,t]
def solves (a b : E) := tag 31 [a,b]

/-- Simultaneous substitution into pure formulas by level expressions.
No input arithmetic variable is captured by a set-theoretic binder. -/
def atomAt {n} (ρ : Fin n → E) : Atom Empty n → E
  | .var i => vr (ρ i)
  | .constant z => z.elim

def atLevels : {n : ℕ} → Fml Empty n → (Fin n → E) → E → E
  | _, .bot, _, _ => fals
  | _, .equal a b, ρ, _ => eqn (atomAt ρ a) (atomAt ρ b)
  | _, .mem a b, ρ, _ => mem (atomAt ρ a) (atomAt ρ b)
  | _, .imp p r, ρ, m => imp (atLevels p ρ m) (atLevels r ρ m)
  | _, .all p, ρ, m => allF (atLevels p (Fin.snoc ρ m) (inc m))

def pureSentence (s : Fml Empty 0) : E := atLevels s Fin.elim0 (k 0)

def bTerm {n} : BLang.Term (Empty ⊕ Fin n) → E
  | .var (.inl e) => e.elim
  | .var (.inr i) => vr (k i.val)
  | .func f ts => match f with
    | ExactFO.Fn.named e => e.elim
    | ExactFO.Fn.shift => sh (bTerm (ts 0))

def bForm : {n : ℕ} → BLang.BoundedFormula Empty n → E
  | _, .falsum => fals
  | _, .equal a b => eqn (bTerm a) (bTerm b)
  | _, .rel r ts => match r with
    | RelationSymbol.membership => mem (bTerm (ts 0)) (bTerm (ts 1))
  | _, .imp p r => imp (bForm p) (bForm r)
  | _, .all p => allF (bForm p)

def nfTerm {n} : (BoffaF.FO.L false).Term (Empty ⊕ Fin n) → E
  | .var (.inl e) => e.elim
  | .var (.inr i) => vr (k i.val)
  | .func f _ => nomatch f

def nfForm : {n : ℕ} → BoffaF.FO.P false n → E
  | _, .falsum => fals
  | _, .equal a b => eqn (nfTerm a) (nfTerm b)
  | _, .rel r ts => match r with
    | BoffaF.FO.Rel.member => mem (nfTerm (ts 0)) (nfTerm (ts 1))
  | _, .imp p r => imp (nfForm p) (nfForm r)
  | _, .all p => allF (nfForm p)

/-- The finite basis consists of the five operations and Extensionality. -/
def nfInput := nfForm BoffaF.FO.nfSentence

/-- This comparison concerns the two *theories*, before arithmetic coding. -/
theorem nf_basis_correct :
    Ground.Consistent BoffaF.FO.nfTheory ↔ Ground.Consistent WeakBoffa.NFTheory :=
  BoffaF.FO.conNF_iff.trans BoffaF.original_iff.symm

def syntaxRules : List R :=
  let n := q 0
  let w := q 1
  let i := q 2
  let x := q 3
  let y := q 4
  [rule (term (vr i)),
   rule (term (sh x)) [term x],
   rule (localTerm n (vr i)) [] [(i,n)],
   rule (localTerm n (sh x)) [localTerm n x],
   rule (form n fals),
   rule (form n (eqn x y)) [localTerm n x,localTerm n y],
   rule (form n (mem x y)) [localTerm n x,localTerm n y],
   rule (form n (imp x y)) [form n x,form n y],
   rule (form n (allF x)) [form (inc n) x],
   rule (env (k 0) (k 0)),
   rule (env (inc n) (.pair x w)) [term x,env n w],
   rule (lookup (inc n) (.pair x w) n x),
   rule (lookup (inc n) (.pair y w) i x) [lookup n w i x] [(i,n)],
   rule (plug n w (vr i) x) [lookup n w i x],
   rule (plug n w (sh x) (sh y)) [plug n w x y],
   rule (node (eqG x y)) [term x,term y],
   rule (node (memG x y)) [term x,term y],
   rule (node (holds n x w)) [env n w,form n x] ]

def branchRules : List R :=
  let i := q 0
  let j := q 1
  let x := q 2
  let y := q 3
  let n := q 4
  let p := q 5
  let w := q 6
  let g := q 7
  let b := q 8
  let a := q 9
  [rule (freshT i (vr j)) [] [(i,j)],
   rule (freshT i (vr j)) [] [(j,i)],
   rule (freshT i (sh x)) [freshT i x],
   rule (freshE i (k 0)),
   rule (freshE i (.pair x w)) [freshT i x,freshE i w],
   rule (freshN i (eqG x y)) [freshT i x,freshT i y],
   rule (freshN i (memG x y)) [freshT i x,freshT i y],
   rule (freshN i (holds n p w)) [freshE i w],
   rule (freshG i (k 0)),
   rule (freshG i (.pair (.pair b a) g)) [freshN i a,freshG i g],
   rule (has (push b a g) b a),
   rule (has (.pair x g) b a) [has g b a] ]

/-- The calculus permits arbitrary signed cuts. At a negative universal
the next parameter must be fresh for the entire current branch. -/
def logicalRules : List R :=
  let z := k 0
  let o := k 1
  let x := q 0
  let y := q 1
  let u := q 2
  let v := q 3
  let n := q 4
  let w := q 5
  let g := q 6
  let d := q 7
  let i := q 8
  let p := q 9
  let r := q 10
  let yes := has g o
  let no := has g z
  let h := fun a => holds n a w
  let shut := closes d g
  [rule shut [yes x,no x],
   rule shut [node x,closes d (push o x g),closes d (push z x g)],
   rule shut [no (h (allF p)),freshG i g,
     closes d (push z (holds (inc n) p (.pair (vr i) w)) g)],
   rule shut [ax x,no (entry x)],
   rule shut [no (eqG x x)],
   rule shut [yes (eqG x y),no (eqG y x)],
   rule shut [yes (eqG x y),yes (eqG y u),no (eqG x u)],
   rule shut [yes (eqG x y),no (eqG (sh x) (sh y))],
   rule shut [yes (memG x y),no (memG u v),yes (eqG x u),yes (eqG y v)],
   rule shut [yes (h fals)],
   rule shut [yes (h (eqn x y)),plug n w x u,plug n w y v,no (eqG u v)],
   rule shut [no (h (eqn x y)),plug n w x u,plug n w y v,yes (eqG u v)],
   rule shut [yes (h (mem x y)),plug n w x u,plug n w y v,no (memG u v)],
   rule shut [no (h (mem x y)),plug n w x u,plug n w y v,yes (memG u v)],
   rule shut [yes (h (imp p r)),yes (h p),no (h r)],
   rule shut [no (h (imp p r)),no (h p)],
   rule shut [no (h (imp p r)),yes (h r)],
   rule shut [yes (h (allF p)),term x,no (holds (inc n) p (.pair x w))] ]

/- Bounded Separation is generated in the final variable context.
The last free variable of the source predicate and every binder above
it are displaced by two slots. Original parameter levels stay fixed. -/
def sepOpen (n p : E) : E :=
  let x := vr (inc (inc n))
  exF (allF (iffF (mem x (vr (inc n))) (andF (mem x (vr n)) p)))

def separationRules : List R :=
  let c := q 0
  let n := q 1
  let i := q 2
  let x := q 3
  let y := q 4
  [rule (deltaVar c n (vr i)) [] [(i,c),(i,n)],
   rule (deltaVar c n (vr (inc (inc i)))) [] [(c,inc i),(i,n)],
   rule (delta c n fals),
   rule (delta c n (eqn x y)) [deltaVar c n x,deltaVar c n y],
   rule (delta c n (mem x y)) [deltaVar c n x,deltaVar c n y],
   rule (delta c n (imp x y)) [delta c n x,delta c n y],
   rule (delta c n (allF (imp (mem (vr (inc (inc n))) x) y)))
     [deltaVar c n x,delta c (inc n) y] [(c,inc n)],
   rule (wrap (k 0) x x),
   rule (wrap (inc n) x (allF y)) [wrap n x y],
   rule (ax y) [delta c (inc c) x,wrap (inc c) (sepOpen c x) y] ]

open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.MacLane

def bFixed : List E :=
  [pureSentence extensionalitySentence,pureSentence emptySentence,
   pureSentence pairingSentence,pureSentence unionSentence,
   pureSentence powerSetSentence,pureSentence ExactZF.infinitySentence,
   pureSentence foundationSentence,pureSentence transitiveContainmentSentence,
   pureSentence rankSentence,bForm ExactFO.Source.bijectiveAx,
   bForm ExactFO.Source.automorphismAx,bForm (ExactFO.Source.cardinalAx MacLane.cmp)]

/-- Relational inverse for the square-shell numbering in Naming.code.
This pairing is distinct from the positive polynomial join for tables. -/
def pairingRules : List R :=
  let x := q 0
  let y := q 1
  [rule (unpack (.add (.mul y y) x) x y) [] [(x,y)],
   rule (unpack (.add (.add (.mul x x) x) y) x y) [] [(y,inc x)] ]

def isNum (i m : E) := atLevels numberFormula ![i] m
def exNum (m p : E) := exF (andF (isNum m (inc m)) p)
def allNum (m p : E) := allF (imp (isNum m (inc m)) p)
def sucGraph (m i p : E) :=
  exNum m (andF p (atLevels PA.Translation.succF ![m,i] (inc m)))
def binaryGraph (op : Fml Empty 3) (m i p r : E) :=
  exNum m (exNum (inc m) (andF p
    (andF r (atLevels op ![m,inc m,i] (inc (inc m))))))
def eqGraph (m p r : E) := exNum m (andF p r)

/-- Recursive evaluator for the syntax of interpreted arithmetic.
A term judgement carries the number m of available levels, the arithmetic
term code, the output level i, and a formula defining its value there.
Bound term variables retain their levels when new witnesses are appended. -/
def interpretationRules : List R :=
  let m := q 0
  let x := q 1
  let i := q 2
  let j := q 3
  let p := q 4
  let r := q 5
  let a := q 6
  let b := q 7
  let t := q 8
  let u := q 9
  let d := inc (inc m)
  let arg := fun l => unpack x (k l) j
  let bin := fun l op => rule (graphT m x i (binaryGraph op m i p r))
    [arg l,unpack j a b,graphT d a m p,graphT d b (inc m) r]
  [rule (graphT m x i (eqn (vr j) (vr i))) [arg 0] [(j,m)],
   rule (graphT m x i (atLevels PA.Translation.emptyF ![i] m))
      [unpack x (k 1) (k 0)],
   rule (graphT m x i (sucGraph m i p)) [arg 2,graphT (inc m) j m p],
   bin 3 PA.Translation.plusF,
   bin 4 PA.Translation.timesF,
   rule (graphF m x fals) [unpack x (k 0) (k 0)],
   rule (graphF m x (eqGraph m p r))
      [arg 1,unpack j a b,graphT (inc m) a m p,graphT (inc m) b m r],
   rule (graphF m x (imp p r))
      [arg 2,unpack j a b,graphF m a p,graphF m b r],
   rule (graphF m x (allNum m p)) [arg 3,graphF (inc m) j p],
   rule (numeral (k 0) t) [unpack t (k 1) (k 0)],
   rule (numeral (inc i) u) [numeral i t,unpack u (k 2) t] ]

/-- The negative of Naming.instanceOf. The number equality is itself
translated by an existential graph, exactly as in Translation.formula. -/
def negInstance (body valueGraph : E) :=
  let test := eqGraph (k 1) (eqn (vr (k 0)) (vr (k 1))) valueGraph
  neg (allNum (k 0) (neg (andF test (neg body))))

def queryRules : List R :=
  let a := q 0
  let n := q 1
  let t := q 2
  let p := q 3
  let r := q 4
  let d := q 5
  let g := q 6
  [rule (closes d g) [has g (k 0) (entry d)],
   rule (solves a n)
     [graphF (k 1) a p,numeral n t,graphT (k 2) t (k 1) r,
      closes (negInstance p r) (k 0)] ]

def shared : List R := (syntaxRules ++ branchRules) ++ logicalRules
def bRules : List R := ((((shared ++ separationRules) ++
  (bFixed.map fun s => rule (ax s))) ++ pairingRules) ++ interpretationRules) ++ queryRules

/-- A harmless unary function is allowed in the pure tableau. Every
pure model can interpret it as the identity. There are no shift axioms
and no translated arithmetic instance in this program. -/
def nfRules : List R := shared ++ [rule (ax nfInput)]

def request := solves (q 0) (q 1)
def nfGoal := Expr.eval (inputs 0 0) (closes (k 0) (k 0))

def source : PA.Checker := ProofCoding.checker bRules request
def target : PA.Predicate := ProofCoding.check nfRules nfGoal

theorem source_meaning (a n : ℕ) :
    (∃ p : ℕ, source.Realize ![a,n,p]) ↔
      Derives bRules (Expr.eval (inputs a n) request) :=
  checker_iff bRules request a n

theorem target_meaning :
    (∃ p : ℕ, PA.standard target p) ↔ Derives nfRules nfGoal :=
  accepts_iff nfRules nfGoal

theorem source_bounded : PA.Macro.BoundedMatrix source :=
  checker_bounded bRules request

theorem target_bounded : PA.Macro.BoundedMatrix target :=
  check_bounded nfRules nfGoal

end ProofCoding.Program
