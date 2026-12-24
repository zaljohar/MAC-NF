import ProofCoding.Program

/-!
# Numeric constructors and derived rule applications

Each lemma is obtained by selecting its rule in the actual finite list.
The arguments after the implicit natural numbers are exactly the body
facts, followed by the strict inequality premises.
-/
namespace ProofCoding.Num
open FirstOrder Language BoffaF.Obstruction
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tup (xs : List ℕ) : ℕ := xs.foldr ProofCoding.join 0
def tag (i : ℕ) (xs : List ℕ) := ProofCoding.join i (tup xs)
/- Object syntax. Zero is reserved for the empty list. -/
def vr (i : ℕ) := tag 0 [i]
def sh (t : ℕ) := tag 1 [t]
def fals := tag 2 []
def eqn (t u : ℕ) := tag 3 [t,u]
def mem (t u : ℕ) := tag 4 [t,u]
def imp (p r : ℕ) := tag 5 [p,r]
def allF (p : ℕ) := tag 6 [p]
def neg (p : ℕ) := imp p fals
def andF (p r : ℕ) := neg (imp p (neg r))
def iffF (p r : ℕ) := andF (imp p r) (imp r p)
def exF (p : ℕ) := neg (allF (neg p))

/- Ground nodes. -/
def eqG (t u : ℕ) := tag 7 [t,u]
def memG (t u : ℕ) := tag 8 [t,u]
def holds (n p w : ℕ) := tag 9 [n,p,w]
def signed (b a : ℕ) : ℕ := ProofCoding.join b a
def push (b a g : ℕ) : ℕ := ProofCoding.join (signed b a) g
def entry (p : ℕ) := holds 0 p 0

/- Predicates for the production rules. -/
def term (t : ℕ) := tag 10 [t]
def localTerm (n t : ℕ) := tag 11 [n,t]
def form (n p : ℕ) := tag 12 [n,p]
def env (n w : ℕ) := tag 13 [n,w]
def lookup (n w i x : ℕ) := tag 14 [n,w,i,x]
def plug (n w t x : ℕ) := tag 15 [n,w,t,x]
def node (a : ℕ) := tag 16 [a]
def freshT (i t : ℕ) := tag 17 [i,t]
def freshE (i w : ℕ) := tag 18 [i,w]
def freshN (i a : ℕ) := tag 19 [i,a]
def freshG (i g : ℕ) := tag 20 [i,g]
def has (g b a : ℕ) := tag 21 [g,b,a]
def ax (s : ℕ) := tag 22 [s]
def closes (extra g : ℕ) := tag 23 [extra,g]
def deltaVar (cut n x : ℕ) := tag 24 [cut,n,x]
def delta (cut n p : ℕ) := tag 25 [cut,n,p]
def wrap (n p r : ℕ) := tag 26 [n,p,r]
def unpack (x a b : ℕ) := tag 27 [x,a,b]
def graphT (m x i p : ℕ) := tag 28 [m,x,i,p]
def graphF (m x p : ℕ) := tag 29 [m,x,p]
def numeral (i t : ℕ) := tag 30 [i,t]
def solves (a b : ℕ) := tag 31 [a,b]


def sepOpen (n p : ℕ) :=
  let x := vr (n+1+1)
  exF (allF (iffF (mem x (vr (n+1))) (andF (mem x (vr n)) p)))

def quoteB {n} (φ : BLang.BoundedFormula Empty n) : ℕ :=
  Expr.eval (inputs 0 0) (Program.bForm φ)

def D (x : ℕ) := Derives Program.bRules x

def Requirements (v : ℕ → ℕ) : List Expr → Prop
  | [] => True
  | e :: es => D (Expr.eval v e) ∧ Requirements v es

def Guards (v : ℕ → ℕ) : List (Expr × Expr) → Prop
  | [] => True
  | t :: ts => Expr.eval v t.1 < Expr.eval v t.2 ∧ Guards v ts

/- Rule applications are compared constructor by constructor. Without this the
unifier expands the pairing polynomial and does arithmetic on open terms. -/
attribute [local irreducible] ProofCoding.join

theorem fire (r : Rule) (memR : r ∈ Program.bRules) (v : ℕ → ℕ)
    (hr : Requirements v r.body) (hg : Guards v r.tests) : D (Expr.eval v r.head) := by
  apply Derives.step r memR v
  · have aux (xs : List (Expr × Expr)) (h : Guards v xs) :
        ∀ t ∈ xs, Expr.eval v t.1 < Expr.eval v t.2 := by
      induction xs with
      | nil => simp
      | cons t ts ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h.1
        · exact ih h.2 u hu
    exact aux _ hg
  · have aux (xs : List Expr) (h : Requirements v xs) :
        ∀ x ∈ xs, D (Expr.eval v x) := by
      induction xs with
      | nil => simp
      | cons t ts ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h.1
        · exact ih h.2 u hu
    exact aux _ hr

theorem fixed {e : Expr} (h : e ∈ Program.bFixed) :
    D (ax (Expr.eval (inputs 0 0) e)) := by
  have hm : Program.rule (Program.ax e) ∈ Program.bRules := by
    have hh := List.mem_map_of_mem (f := fun s => Program.rule (Program.ax s)) h
    simp only [Program.bRules,List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr hh)))
  exact fire _ hm (inputs 0 0) trivial trivial

theorem syntaxMem {r : Rule} (h : r ∈ Program.syntaxRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

theorem syntax0 {i : ℕ} :
    D ((term (vr i))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨0,by decide⟩))
    (fun | 2 => i | _ => 0) trivial trivial

theorem syntax1 {x : ℕ}
    (h0 : D (term x)) :
    D ((term (sh x))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨1,by decide⟩))
    (fun | 3 => x | _ => 0) ⟨h0,trivial⟩ trivial

theorem syntax2 {n i : ℕ}
    (c0 : i < n) :
    D ((localTerm n (vr i))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨2,by decide⟩))
    (fun | 0 => n | 2 => i | _ => 0) trivial ⟨c0,trivial⟩

theorem syntax3 {n x : ℕ}
    (h0 : D (localTerm n x)) :
    D ((localTerm n (sh x))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨3,by decide⟩))
    (fun | 0 => n | 3 => x | _ => 0) ⟨h0,trivial⟩ trivial

theorem syntax4 {n : ℕ} :
    D ((form n fals)) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => n | _ => 0) trivial trivial

theorem syntax5 {n x y : ℕ}
    (h0 : D (localTerm n x))
    (h1 : D (localTerm n y)) :
    D ((form n (eqn x y))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem syntax6 {n x y : ℕ}
    (h0 : D (localTerm n x))
    (h1 : D (localTerm n y)) :
    D ((form n (mem x y))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem syntax7 {n x y : ℕ}
    (h0 : D (form n x))
    (h1 : D (form n y)) :
    D ((form n (imp x y))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨7,by decide⟩))
    (fun | 0 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem syntax8 {n x : ℕ}
    (h0 : D (form (n+1) x)) :
    D ((form n (allF x))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨8,by decide⟩))
    (fun | 0 => n | 3 => x | _ => 0) ⟨h0,trivial⟩ trivial

theorem syntax9 :
    D ((env 0 0)) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨9,by decide⟩))
    (fun _ => 0) trivial trivial

theorem syntax10 {n w x : ℕ}
    (h0 : D (term x))
    (h1 : D (env n w)) :
    D ((env (n+1) (ProofCoding.join x w))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨10,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem syntax11 {n w x : ℕ} :
    D ((lookup (n+1) (ProofCoding.join x w) n x)) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨11,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | _ => 0) trivial trivial

theorem syntax12 {n w i x y : ℕ}
    (h0 : D (lookup n w i x))
    (c0 : i < n) :
    D ((lookup (n+1) (ProofCoding.join y w) i x)) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨12,by decide⟩))
    (fun | 0 => n | 1 => w | 2 => i | 3 => x | 4 => y | _ => 0) ⟨h0,trivial⟩ ⟨c0,trivial⟩

theorem syntax13 {n w i x : ℕ}
    (h0 : D (lookup n w i x)) :
    D ((plug n w (vr i) x)) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨13,by decide⟩))
    (fun | 0 => n | 1 => w | 2 => i | 3 => x | _ => 0) ⟨h0,trivial⟩ trivial

theorem syntax14 {n w x y : ℕ}
    (h0 : D (plug n w x y)) :
    D ((plug n w (sh x) (sh y))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨14,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | 4 => y | _ => 0) ⟨h0,trivial⟩ trivial

theorem syntax15 {x y : ℕ}
    (h0 : D (term x))
    (h1 : D (term y)) :
    D ((node (eqG x y))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨15,by decide⟩))
    (fun | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem syntax16 {x y : ℕ}
    (h0 : D (term x))
    (h1 : D (term y)) :
    D ((node (memG x y))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨16,by decide⟩))
    (fun | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem syntax17 {n w x : ℕ}
    (h0 : D (env n w))
    (h1 : D (form n x)) :
    D ((node (holds n x w))) :=
  fire _ (syntaxMem (Program.syntaxRules.get_mem ⟨17,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem branchMem {r : Rule} (h : r ∈ Program.branchRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

theorem branch0 {i j : ℕ}
    (c0 : i < j) :
    D ((freshT i (vr j))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨0,by decide⟩))
    (fun | 0 => i | 1 => j | _ => 0) trivial ⟨c0,trivial⟩

theorem branch1 {i j : ℕ}
    (c0 : j < i) :
    D ((freshT i (vr j))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨1,by decide⟩))
    (fun | 0 => i | 1 => j | _ => 0) trivial ⟨c0,trivial⟩

theorem branch2 {i x : ℕ}
    (h0 : D (freshT i x)) :
    D ((freshT i (sh x))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨2,by decide⟩))
    (fun | 0 => i | 2 => x | _ => 0) ⟨h0,trivial⟩ trivial

theorem branch3 {i : ℕ} :
    D ((freshE i 0)) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨3,by decide⟩))
    (fun | 0 => i | _ => 0) trivial trivial

theorem branch4 {i x w : ℕ}
    (h0 : D (freshT i x))
    (h1 : D (freshE i w)) :
    D ((freshE i (ProofCoding.join x w))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => i | 2 => x | 6 => w | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem branch5 {i x y : ℕ}
    (h0 : D (freshT i x))
    (h1 : D (freshT i y)) :
    D ((freshN i (eqG x y))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => i | 2 => x | 3 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem branch6 {i x y : ℕ}
    (h0 : D (freshT i x))
    (h1 : D (freshT i y)) :
    D ((freshN i (memG x y))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => i | 2 => x | 3 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem branch7 {i n p w : ℕ}
    (h0 : D (freshE i w)) :
    D ((freshN i (holds n p w))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨7,by decide⟩))
    (fun | 0 => i | 4 => n | 5 => p | 6 => w | _ => 0) ⟨h0,trivial⟩ trivial

theorem branch8 {i : ℕ} :
    D ((freshG i 0)) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨8,by decide⟩))
    (fun | 0 => i | _ => 0) trivial trivial

theorem branch9 {i g b a : ℕ}
    (h0 : D (freshN i a))
    (h1 : D (freshG i g)) :
    D ((freshG i (ProofCoding.join (ProofCoding.join b a) g))) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨9,by decide⟩))
    (fun | 0 => i | 7 => g | 8 => b | 9 => a | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem branch10 {g b a : ℕ} :
    D ((has (push b a g) b a)) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨10,by decide⟩))
    (fun | 7 => g | 8 => b | 9 => a | _ => 0) trivial trivial

theorem branch11 {x g b a : ℕ}
    (h0 : D (has g b a)) :
    D ((has (ProofCoding.join x g) b a)) :=
  fire _ (branchMem (Program.branchRules.get_mem ⟨11,by decide⟩))
    (fun | 2 => x | 7 => g | 8 => b | 9 => a | _ => 0) ⟨h0,trivial⟩ trivial

theorem logicalMem {r : Rule} (h : r ∈ Program.logicalRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

theorem logical0 {x g d : ℕ}
    (h0 : D (has g 1 x))
    (h1 : D (has g 0 x)) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨0,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem logical1 {x g d : ℕ}
    (h0 : D (node x))
    (h1 : D (closes d (push 1 x g)))
    (h2 : D (closes d (push 0 x g))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨1,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

theorem logical2 {n w g d i p : ℕ}
    (h0 : D (has g 0 (holds n (allF p) w)))
    (h1 : D (freshG i g))
    (h2 : D (closes d (push 0 (holds (n+1) p (ProofCoding.join (vr i) w)) g))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨2,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 8 => i | 9 => p | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

theorem logical3 {x g d : ℕ}
    (h0 : D (ax x))
    (h1 : D (has g 0 (entry x))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨3,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem logical4 {x g d : ℕ}
    (h0 : D (has g 0 (eqG x x))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,trivial⟩ trivial

theorem logical5 {x y g d : ℕ}
    (h0 : D (has g 1 (eqG x y)))
    (h1 : D (has g 0 (eqG y x))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => x | 1 => y | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem logical6 {x y u g d : ℕ}
    (h0 : D (has g 1 (eqG x y)))
    (h1 : D (has g 1 (eqG y u)))
    (h2 : D (has g 0 (eqG x u))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

theorem logical7 {x y g d : ℕ}
    (h0 : D (has g 1 (eqG x y)))
    (h1 : D (has g 0 (eqG (sh x) (sh y)))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨7,by decide⟩))
    (fun | 0 => x | 1 => y | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem logical8 {x y u v g d : ℕ}
    (h0 : D (has g 1 (memG x y)))
    (h1 : D (has g 0 (memG u v)))
    (h2 : D (has g 1 (eqG x u)))
    (h3 : D (has g 1 (eqG y v))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨8,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

theorem logical9 {n w g d : ℕ}
    (h0 : D (has g 1 (holds n fals w))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨9,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,trivial⟩ trivial

theorem logical10 {x y u v n w g d : ℕ}
    (h0 : D (has g 1 (holds n (eqn x y) w)))
    (h1 : D (plug n w x u))
    (h2 : D (plug n w y v))
    (h3 : D (has g 0 (eqG u v))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨10,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

theorem logical11 {x y u v n w g d : ℕ}
    (h0 : D (has g 0 (holds n (eqn x y) w)))
    (h1 : D (plug n w x u))
    (h2 : D (plug n w y v))
    (h3 : D (has g 1 (eqG u v))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨11,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

theorem logical12 {x y u v n w g d : ℕ}
    (h0 : D (has g 1 (holds n (mem x y) w)))
    (h1 : D (plug n w x u))
    (h2 : D (plug n w y v))
    (h3 : D (has g 0 (memG u v))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨12,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

theorem logical13 {x y u v n w g d : ℕ}
    (h0 : D (has g 0 (holds n (mem x y) w)))
    (h1 : D (plug n w x u))
    (h2 : D (plug n w y v))
    (h3 : D (has g 1 (memG u v))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨13,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

theorem logical14 {n w g d p r : ℕ}
    (h0 : D (has g 1 (holds n (imp p r) w)))
    (h1 : D (has g 1 (holds n p w)))
    (h2 : D (has g 0 (holds n r w))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨14,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | 10 => r | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

theorem logical15 {n w g d p r : ℕ}
    (h0 : D (has g 0 (holds n (imp p r) w)))
    (h1 : D (has g 0 (holds n p w))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨15,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | 10 => r | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem logical16 {n w g d p r : ℕ}
    (h0 : D (has g 0 (holds n (imp p r) w)))
    (h1 : D (has g 1 (holds n r w))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨16,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | 10 => r | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem logical17 {x n w g d p : ℕ}
    (h0 : D (has g 1 (holds n (allF p) w)))
    (h1 : D (term x))
    (h2 : D (has g 0 (holds (n+1) p (ProofCoding.join x w)))) :
    D (closes d g) :=
  fire _ (logicalMem (Program.logicalRules.get_mem ⟨17,by decide⟩))
    (fun | 0 => x | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

theorem separationMem {r : Rule} (h : r ∈ Program.separationRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

theorem separation0 {c n i : ℕ}
    (c0 : i < c)
    (c1 : i < n) :
    D ((deltaVar c n (vr i))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨0,by decide⟩))
    (fun | 0 => c | 1 => n | 2 => i | _ => 0) trivial ⟨c0,c1,trivial⟩

theorem separation1 {c n i : ℕ}
    (c0 : c < i+1)
    (c1 : i < n) :
    D ((deltaVar c n (vr (i+1+1)))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨1,by decide⟩))
    (fun | 0 => c | 1 => n | 2 => i | _ => 0) trivial ⟨c0,c1,trivial⟩

theorem separation2 {c n : ℕ} :
    D ((delta c n fals)) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨2,by decide⟩))
    (fun | 0 => c | 1 => n | _ => 0) trivial trivial

theorem separation3 {c n x y : ℕ}
    (h0 : D (deltaVar c n x))
    (h1 : D (deltaVar c n y)) :
    D ((delta c n (eqn x y))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨3,by decide⟩))
    (fun | 0 => c | 1 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem separation4 {c n x y : ℕ}
    (h0 : D (deltaVar c n x))
    (h1 : D (deltaVar c n y)) :
    D ((delta c n (mem x y))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => c | 1 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem separation5 {c n x y : ℕ}
    (h0 : D (delta c n x))
    (h1 : D (delta c n y)) :
    D ((delta c n (imp x y))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => c | 1 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem separation6 {c n x y : ℕ}
    (h0 : D (deltaVar c n x))
    (h1 : D (delta c (n+1) y))
    (c0 : c < n+1) :
    D ((delta c n (allF (imp (mem (vr (n+1+1)) x) y)))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => c | 1 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ ⟨c0,trivial⟩

theorem separation7 {x : ℕ} :
    D ((wrap 0 x x)) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨7,by decide⟩))
    (fun | 3 => x | _ => 0) trivial trivial

theorem separation8 {n x y : ℕ}
    (h0 : D (wrap n x y)) :
    D ((wrap (n+1) x (allF y))) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨8,by decide⟩))
    (fun | 1 => n | 3 => x | 4 => y | _ => 0) ⟨h0,trivial⟩ trivial

theorem separation9 {c x y : ℕ}
    (h0 : D (delta c (c+1) x))
    (h1 : D (wrap (c+1) (sepOpen c x) y)) :
    D ((ax y)) :=
  fire _ (separationMem (Program.separationRules.get_mem ⟨9,by decide⟩))
    (fun | 0 => c | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

theorem queryMem {r : Rule} (h : r ∈ Program.queryRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

theorem query0 {d g : ℕ}
    (h0 : D (has g 0 (entry d))) :
    D ((closes d g)) :=
  fire _ (queryMem (Program.queryRules.get_mem ⟨0,by decide⟩))
    (fun | 5 => d | 6 => g | _ => 0) ⟨h0,trivial⟩ trivial

theorem interpretationMem {r : Rule} (h : r ∈ Program.interpretationRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

theorem pairingMem {r : Rule} (h : r ∈ Program.pairingRules) : r ∈ Program.bRules := by
  simp only [Program.bRules,Program.shared,List.mem_append]
  tauto

end ProofCoding.Num
