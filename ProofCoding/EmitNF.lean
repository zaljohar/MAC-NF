import ProofCoding.EmbedB

/-!
# Forward translation for NF

The finite-basis calculus has no function symbols and one nonlogical
sentence. Each translated leaf uses only a common rule or this one input.
The reduction of full NF to the finite basis is the previously proved
consistency equivalence. The translation from a finite-basis refutation
is by induction on the actual tableau tree.
-/

namespace ProofCoding
open FirstOrder Language StrictHomogeneity

namespace Num.ReadNF

set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

attribute [local irreducible] ProofCoding.join

/-- Specialize the shared inference rules to the NF program. -/
def Issued (x : ℕ) := Derives Program.nfRules x

private def Needs (v : ℕ → ℕ) : List Expr → Prop
  | [] => True
  | e :: es => Issued (Expr.eval v e) ∧ Needs v es

private theorem produce (r : Rule) (memR : r ∈ Program.nfRules) (v : ℕ → ℕ)
    (hr : Needs v r.body) (hg : Guards v r.tests) : Issued (Expr.eval v r.head) := by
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
  · have aux (xs : List Expr) (h : Needs v xs) :
        ∀ x ∈ xs, Issued (Expr.eval v x) := by
      induction xs with
      | nil => simp
      | cons t ts ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact h.1
        · exact ih h.2 u hu
    exact aux _ hr

private theorem nf_syntaxMem {r : Rule} (h : r ∈ Program.syntaxRules) : r ∈ Program.nfRules := by
  simp only [Program.nfRules,Program.shared,List.mem_append]
  tauto

private theorem nf_syntax0 {i : ℕ} :
    Issued ((term (vr i))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨0,by decide⟩))
    (fun | 2 => i | _ => 0) trivial trivial

private theorem nf_syntax2 {n i : ℕ}
    (c0 : i < n) :
    Issued ((localTerm n (vr i))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨2,by decide⟩))
    (fun | 0 => n | 2 => i | _ => 0) trivial ⟨c0,trivial⟩

private theorem nf_syntax4 {n : ℕ} :
    Issued ((form n fals)) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => n | _ => 0) trivial trivial

private theorem nf_syntax5 {n x y : ℕ}
    (h0 : Issued (localTerm n x))
    (h1 : Issued (localTerm n y)) :
    Issued ((form n (eqn x y))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_syntax6 {n x y : ℕ}
    (h0 : Issued (localTerm n x))
    (h1 : Issued (localTerm n y)) :
    Issued ((form n (mem x y))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_syntax7 {n x y : ℕ}
    (h0 : Issued (form n x))
    (h1 : Issued (form n y)) :
    Issued ((form n (imp x y))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨7,by decide⟩))
    (fun | 0 => n | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_syntax8 {n x : ℕ}
    (h0 : Issued (form (n+1) x)) :
    Issued ((form n (allF x))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨8,by decide⟩))
    (fun | 0 => n | 3 => x | _ => 0) ⟨h0,trivial⟩ trivial

private theorem nf_syntax9 :
    Issued ((env 0 0)) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨9,by decide⟩))
    (fun _ => 0) trivial trivial

private theorem nf_syntax10 {n w x : ℕ}
    (h0 : Issued (term x))
    (h1 : Issued (env n w)) :
    Issued ((env (n+1) (ProofCoding.join x w))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨10,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_syntax11 {n w x : ℕ} :
    Issued ((lookup (n+1) (ProofCoding.join x w) n x)) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨11,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | _ => 0) trivial trivial

private theorem nf_syntax12 {n w i x y : ℕ}
    (h0 : Issued (lookup n w i x))
    (c0 : i < n) :
    Issued ((lookup (n+1) (ProofCoding.join y w) i x)) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨12,by decide⟩))
    (fun | 0 => n | 1 => w | 2 => i | 3 => x | 4 => y | _ => 0) ⟨h0,trivial⟩ ⟨c0,trivial⟩

private theorem nf_syntax13 {n w i x : ℕ}
    (h0 : Issued (lookup n w i x)) :
    Issued ((plug n w (vr i) x)) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨13,by decide⟩))
    (fun | 0 => n | 1 => w | 2 => i | 3 => x | _ => 0) ⟨h0,trivial⟩ trivial

private theorem nf_syntax15 {x y : ℕ}
    (h0 : Issued (term x))
    (h1 : Issued (term y)) :
    Issued ((node (eqG x y))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨15,by decide⟩))
    (fun | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_syntax16 {x y : ℕ}
    (h0 : Issued (term x))
    (h1 : Issued (term y)) :
    Issued ((node (memG x y))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨16,by decide⟩))
    (fun | 3 => x | 4 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_syntax17 {n w x : ℕ}
    (h0 : Issued (env n w))
    (h1 : Issued (form n x)) :
    Issued ((node (holds n x w))) :=
  produce _ (nf_syntaxMem (Program.syntaxRules.get_mem ⟨17,by decide⟩))
    (fun | 0 => n | 1 => w | 3 => x | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_branchMem {r : Rule} (h : r ∈ Program.branchRules) : r ∈ Program.nfRules := by
  simp only [Program.nfRules,Program.shared,List.mem_append]
  tauto

private theorem nf_branch0 {i j : ℕ}
    (c0 : i < j) :
    Issued ((freshT i (vr j))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨0,by decide⟩))
    (fun | 0 => i | 1 => j | _ => 0) trivial ⟨c0,trivial⟩

private theorem nf_branch1 {i j : ℕ}
    (c0 : j < i) :
    Issued ((freshT i (vr j))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨1,by decide⟩))
    (fun | 0 => i | 1 => j | _ => 0) trivial ⟨c0,trivial⟩

private theorem nf_branch3 {i : ℕ} :
    Issued ((freshE i 0)) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨3,by decide⟩))
    (fun | 0 => i | _ => 0) trivial trivial

private theorem nf_branch4 {i x w : ℕ}
    (h0 : Issued (freshT i x))
    (h1 : Issued (freshE i w)) :
    Issued ((freshE i (ProofCoding.join x w))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => i | 2 => x | 6 => w | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_branch5 {i x y : ℕ}
    (h0 : Issued (freshT i x))
    (h1 : Issued (freshT i y)) :
    Issued ((freshN i (eqG x y))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => i | 2 => x | 3 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_branch6 {i x y : ℕ}
    (h0 : Issued (freshT i x))
    (h1 : Issued (freshT i y)) :
    Issued ((freshN i (memG x y))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => i | 2 => x | 3 => y | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_branch7 {i n p w : ℕ}
    (h0 : Issued (freshE i w)) :
    Issued ((freshN i (holds n p w))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨7,by decide⟩))
    (fun | 0 => i | 4 => n | 5 => p | 6 => w | _ => 0) ⟨h0,trivial⟩ trivial

private theorem nf_branch8 {i : ℕ} :
    Issued ((freshG i 0)) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨8,by decide⟩))
    (fun | 0 => i | _ => 0) trivial trivial

private theorem nf_branch9 {i g b a : ℕ}
    (h0 : Issued (freshN i a))
    (h1 : Issued (freshG i g)) :
    Issued ((freshG i (ProofCoding.join (ProofCoding.join b a) g))) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨9,by decide⟩))
    (fun | 0 => i | 7 => g | 8 => b | 9 => a | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_branch10 {g b a : ℕ} :
    Issued ((has (push b a g) b a)) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨10,by decide⟩))
    (fun | 7 => g | 8 => b | 9 => a | _ => 0) trivial trivial

private theorem nf_branch11 {x g b a : ℕ}
    (h0 : Issued (has g b a)) :
    Issued ((has (ProofCoding.join x g) b a)) :=
  produce _ (nf_branchMem (Program.branchRules.get_mem ⟨11,by decide⟩))
    (fun | 2 => x | 7 => g | 8 => b | 9 => a | _ => 0) ⟨h0,trivial⟩ trivial

private theorem nf_logicalMem {r : Rule} (h : r ∈ Program.logicalRules) : r ∈ Program.nfRules := by
  simp only [Program.nfRules,Program.shared,List.mem_append]
  tauto

private theorem nf_logical0 {x g d : ℕ}
    (h0 : Issued (has g 1 x))
    (h1 : Issued (has g 0 x)) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨0,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_logical1 {x g d : ℕ}
    (h0 : Issued (node x))
    (h1 : Issued (closes d (push 1 x g)))
    (h2 : Issued (closes d (push 0 x g))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨1,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

private theorem nf_logical2 {n w g d i p : ℕ}
    (h0 : Issued (has g 0 (holds n (allF p) w)))
    (h1 : Issued (freshG i g))
    (h2 : Issued (closes d (push 0 (holds (n+1) p (ProofCoding.join (vr i) w)) g))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨2,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 8 => i | 9 => p | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

private theorem nf_logical3 {x g d : ℕ}
    (h0 : Issued (ax x))
    (h1 : Issued (has g 0 (entry x))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨3,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_logical4 {x g d : ℕ}
    (h0 : Issued (has g 0 (eqG x x))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨4,by decide⟩))
    (fun | 0 => x | 6 => g | 7 => d | _ => 0) ⟨h0,trivial⟩ trivial

private theorem nf_logical5 {x y g d : ℕ}
    (h0 : Issued (has g 1 (eqG x y)))
    (h1 : Issued (has g 0 (eqG y x))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨5,by decide⟩))
    (fun | 0 => x | 1 => y | 6 => g | 7 => d | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_logical6 {x y u g d : ℕ}
    (h0 : Issued (has g 1 (eqG x y)))
    (h1 : Issued (has g 1 (eqG y u)))
    (h2 : Issued (has g 0 (eqG x u))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨6,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

private theorem nf_logical8 {x y u v g d : ℕ}
    (h0 : Issued (has g 1 (memG x y)))
    (h1 : Issued (has g 0 (memG u v)))
    (h2 : Issued (has g 1 (eqG x u)))
    (h3 : Issued (has g 1 (eqG y v))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨8,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

private theorem nf_logical9 {n w g d : ℕ}
    (h0 : Issued (has g 1 (holds n fals w))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨9,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,trivial⟩ trivial

private theorem nf_logical10 {x y u v n w g d : ℕ}
    (h0 : Issued (has g 1 (holds n (eqn x y) w)))
    (h1 : Issued (plug n w x u))
    (h2 : Issued (plug n w y v))
    (h3 : Issued (has g 0 (eqG u v))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨10,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

private theorem nf_logical11 {x y u v n w g d : ℕ}
    (h0 : Issued (has g 0 (holds n (eqn x y) w)))
    (h1 : Issued (plug n w x u))
    (h2 : Issued (plug n w y v))
    (h3 : Issued (has g 1 (eqG u v))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨11,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

private theorem nf_logical12 {x y u v n w g d : ℕ}
    (h0 : Issued (has g 1 (holds n (mem x y) w)))
    (h1 : Issued (plug n w x u))
    (h2 : Issued (plug n w y v))
    (h3 : Issued (has g 0 (memG u v))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨12,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

private theorem nf_logical13 {x y u v n w g d : ℕ}
    (h0 : Issued (has g 0 (holds n (mem x y) w)))
    (h1 : Issued (plug n w x u))
    (h2 : Issued (plug n w y v))
    (h3 : Issued (has g 1 (memG u v))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨13,by decide⟩))
    (fun | 0 => x | 1 => y | 2 => u | 3 => v | 4 => n | 5 => w | 6 => g | 7 => d | _ => 0) ⟨h0,h1,h2,h3,trivial⟩ trivial

private theorem nf_logical14 {n w g d p r : ℕ}
    (h0 : Issued (has g 1 (holds n (imp p r) w)))
    (h1 : Issued (has g 1 (holds n p w)))
    (h2 : Issued (has g 0 (holds n r w))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨14,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | 10 => r | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

private theorem nf_logical15 {n w g d p r : ℕ}
    (h0 : Issued (has g 0 (holds n (imp p r) w)))
    (h1 : Issued (has g 0 (holds n p w))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨15,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | 10 => r | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_logical16 {n w g d p r : ℕ}
    (h0 : Issued (has g 0 (holds n (imp p r) w)))
    (h1 : Issued (has g 1 (holds n r w))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨16,by decide⟩))
    (fun | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | 10 => r | _ => 0) ⟨h0,h1,trivial⟩ trivial

private theorem nf_logical17 {x n w g d p : ℕ}
    (h0 : Issued (has g 1 (holds n (allF p) w)))
    (h1 : Issued (term x))
    (h2 : Issued (has g 0 (holds (n+1) p (ProofCoding.join x w)))) :
    Issued (closes d g) :=
  produce _ (nf_logicalMem (Program.logicalRules.get_mem ⟨17,by decide⟩))
    (fun | 0 => x | 4 => n | 5 => w | 6 => g | 7 => d | 9 => p | _ => 0) ⟨h0,h1,h2,trivial⟩ trivial

abbrev NF := BoffaF.FO.L false

def quoteNF {n} (p : Ground.Form NF n) : ℕ :=
  Expr.eval (inputs 0 0) (Program.nfForm p)

/-- Stated for a variable expression, so that no closed numeral code is computed. -/
private theorem axiom_rule (e : Expr) (h : Program.rule (Program.ax e) ∈ Program.nfRules) :
    Issued (ax (Expr.eval (inputs 0 0) e)) :=
  produce _ h (inputs 0 0) trivial trivial

private theorem basis (s : NF.Sentence) (h : s ∈ BoffaF.FO.nfTheory) :
    Issued (ax (quoteNF s)) := by
  change s = BoffaF.FO.nfSentence at h
  subst s
  have hm : Program.rule (Program.ax Program.nfInput) ∈ Program.nfRules := by
    rw [Program.nfRules, List.mem_append]
    exact Or.inr List.mem_cons_self
  exact axiom_rule Program.nfInput hm

abbrev T := Ground.Terms NF
abbrev W (n : ℕ) := Ground.Env NF n
abbrev N := Ground.Node NF
abbrev Context := List (Bool × N)

def tm : T → ℕ
  | .var i => vr i
  | .func f _ => nomatch f

def loc {n} (t : NF.Term (Empty ⊕ Fin n)) : ℕ :=
  Expr.eval (inputs 0 0) (Program.nfTerm t)

def stack : {n : ℕ} → W n → ℕ
  | 0, _ => 0
  | n+1, w => join (tm (w (Fin.last n))) (stack (fun i : Fin n => w i.castSucc))

def atomCode : N → ℕ
  | .eq s t => eqG (tm s) (tm t)
  | .rel r ts => match r with
    | BoffaF.FO.Rel.member => memG (tm (ts 0)) (tm (ts 1))
  | @Ground.Node.holds _ n φ w => holds n (quoteNF φ) (stack w)

def branch : Context → ℕ
  | [] => 0
  | (b,a) :: Γ => push b.toNat (atomCode a) (branch Γ)

variable {n : ℕ}

theorem stack_snoc (w : W n) (x : T) :
    stack (Fin.snoc w x) = join (tm x) (stack w) := by
  have eq : (fun i : Fin n => Fin.snoc (α := fun _ => T) w x i.castSucc) = w :=
    by funext i; simp only [Fin.snoc_castSucc]
  rw [stack,Fin.snoc_last,eq]

theorem tm_ok (s : T) : Issued (term (tm s)) := by
  induction s with
  | var i => exact nf_syntax0 (i := i)
  | func f _ _ => cases f

theorem loc_ok (s : NF.Term (Empty ⊕ Fin n)) : Issued (localTerm n (loc s)) := by
  induction s with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact nf_syntax2 i.isLt
  | func f _ _ => cases f

theorem form_ok (p : Ground.Form NF n) : Issued (form n (quoteNF p)) := by
  induction p with
  | falsum => exact nf_syntax4
  | equal x y => exact nf_syntax5 (loc_ok x) (loc_ok y)
  | rel r ts =>
    cases r with
    | member => exact nf_syntax6 (loc_ok (ts 0)) (loc_ok (ts 1))
  | imp _ _ hp hq => exact nf_syntax7 hp hq
  | all _ hp => exact nf_syntax8 hp

theorem env_ok (w : W n) : Issued (env n (stack w)) := by
  induction n with
  | zero => exact nf_syntax9
  | succ n ih => exact nf_syntax10 (tm_ok (w (Fin.last n))) (ih (fun i => w i.castSucc))

theorem found (w : W n) (i : Fin n) :
    Issued (lookup n (stack w) i.val (tm (w i))) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact nf_syntax11 (n := n) (w := stack (fun k : Fin n => w k.castSucc))
        (x := tm (w (Fin.last n)))
    · exact nf_syntax12 (y := tm (w (Fin.last n))) (ih (fun k => w k.castSucc) j) j.isLt

theorem plug_ok (w : W n) (s : NF.Term (Empty ⊕ Fin n)) :
    Issued (plug n (stack w) (loc s) (tm (Ground.plug w s))) := by
  induction s with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => exact nf_syntax13 (found w i)
  | func f _ _ => cases f

theorem node_ok (a : N) : Issued (node (atomCode a)) := by
  cases a with
  | eq x y => exact nf_syntax15 (tm_ok x) (tm_ok y)
  | rel r ts =>
    cases r with
    | member => exact nf_syntax16 (tm_ok (ts 0)) (tm_ok (ts 1))
  | holds φ w => exact nf_syntax17 (env_ok w) (form_ok φ)

theorem tm_fresh (s : T) (i : ℕ) (h : i ∉ s.varFinset) : Issued (freshT i (tm s)) := by
  induction s with
  | var j =>
    have ne : i ≠ j := fun e => h (Finset.mem_singleton.mpr e)
    rcases lt_or_gt_of_ne ne with a | b
    · exact nf_branch0 a
    · exact nf_branch1 b
  | func f _ _ => cases f

theorem env_fresh (w : W n) (i : ℕ) (h : ∀ a, i ∉ (w a).varFinset) :
    Issued (freshE i (stack w)) := by
  induction n with
  | zero => exact nf_branch3
  | succ n ih =>
    exact nf_branch4 (tm_fresh _ i (h (Fin.last n)))
      (ih (fun a => w a.castSucc) (fun a => h a.castSucc))

theorem node_fresh (a : N) (i : ℕ) (h : i ∉ Ground.supp a) :
    Issued (freshN i (atomCode a)) := by
  cases a with
  | eq x y =>
    exact nf_branch5 (tm_fresh x i (fun e => h (Finset.mem_union.mpr (Or.inl e))))
      (tm_fresh y i (fun e => h (Finset.mem_union.mpr (Or.inr e))))
  | rel r ts =>
    cases r with
    | member =>
      have ht (k : Fin 2) : i ∉ (ts k).varFinset :=
        fun e => h (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,e⟩)
      exact nf_branch6 (tm_fresh _ i (ht 0)) (tm_fresh _ i (ht 1))
  | holds φ w =>
    exact nf_branch7 (p := quoteNF φ) (env_fresh w i (fun k e =>
      h (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,e⟩)))

theorem branch_fresh (Γ : Context) (i : ℕ) (h : ∀ a ∈ Γ, i ∉ Ground.supp a.2) :
    Issued (freshG i (branch Γ)) := by
  induction Γ with
  | nil => exact nf_branch8
  | cons a Γ ih =>
    obtain ⟨b,x⟩ := a
    exact nf_branch9 (b := b.toNat) (node_fresh x i (h _ List.mem_cons_self))
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem present {Γ : Context} {b : Bool} {a : N} (h : (b,a) ∈ Γ) :
    Issued (has (branch Γ) b.toNat (atomCode a)) := by
  induction Γ with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons q Γ ih =>
    rcases List.mem_cons.mp h with e | h'
    · subst q
      exact nf_branch10 (g := branch Γ) (b := b.toNat) (a := atomCode a)
    · obtain ⟨c,x⟩ := q
      exact nf_branch11 (x := signed c.toNat (atomCode x)) (ih h')

/-! Every forbidden pattern closes the corresponding numerical branch. -/

theorem at_index {k : ℕ} (u v : W k) (i : Fin k) :
    (true,Ground.Node.eq (u i) (v i)) ∈ Ground.pointwise u v :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem initial {Γ Δ : Context}
    (h : Ground.Bad BoffaF.FO.nfTheory Δ) (sub : Δ ⊆ Γ) :
    Issued (closes 0 (branch Γ)) := by
  have seen {b : Bool} {x : N} (m : (b,x) ∈ Δ) :
      Issued (has (branch Γ) b.toNat (atomCode x)) := present (sub m)
  cases h with
  | source s hs =>
    exact nf_logical3 (basis s hs) (seen List.mem_cons_self)
  | refl x =>
    exact nf_logical4 (x := tm x) (seen List.mem_cons_self)
  | symm x y =>
    exact nf_logical5 (x := tm x) (y := tm y)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
  | trans x y z =>
    exact nf_logical6 (x := tm x) (y := tm y) (u := tm z)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
      (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  | func f _ _ => cases f
  | rel r u v =>
    cases r with
    | member =>
      exact nf_logical8 (x := tm (u 0)) (y := tm (u 1)) (u := tm (v 0)) (v := tm (v 1))
        (seen List.mem_cons_self)
        (seen (List.mem_cons_of_mem _ List.mem_cons_self))
        (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (at_index u v 0))))
        (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (at_index u v 1))))
  | @bot n w =>
    exact nf_logical9 (n := n) (w := stack w) (seen List.mem_cons_self)
  | @eq n w x y b =>
    have base := seen List.mem_cons_self
    have other := seen (List.mem_cons_of_mem _ List.mem_cons_self)
    cases b
    · exact nf_logical11 (n := n) (w := stack w) (x := loc x) (y := loc y)
        base (plug_ok w x) (plug_ok w y) other
    · exact nf_logical10 (n := n) (w := stack w) (x := loc x) (y := loc y)
        base (plug_ok w x) (plug_ok w y) other
  | @atom n k w r ts b =>
    cases r with
    | member =>
      have base := seen List.mem_cons_self
      have other := seen (List.mem_cons_of_mem _ List.mem_cons_self)
      cases b
      · exact nf_logical13 (n := n) (w := stack w) (x := loc (ts 0)) (y := loc (ts 1))
          base (plug_ok w (ts 0)) (plug_ok w (ts 1)) other
      · exact nf_logical12 (n := n) (w := stack w) (x := loc (ts 0)) (y := loc (ts 1))
          base (plug_ok w (ts 0)) (plug_ok w (ts 1)) other
  | @mp n w p r =>
    exact nf_logical14 (n := n) (w := stack w) (p := quoteNF p) (r := quoteNF r)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
      (seen (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  | @impLeft n w p r =>
    exact nf_logical15 (n := n) (w := stack w) (p := quoteNF p) (r := quoteNF r)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
  | @impRight n w p r =>
    exact nf_logical16 (n := n) (w := stack w) (p := quoteNF p) (r := quoteNF r)
      (seen List.mem_cons_self)
      (seen (List.mem_cons_of_mem _ List.mem_cons_self))
  | @all n w p t =>
    have atNext := seen (List.mem_cons_of_mem _ List.mem_cons_self)
    change Issued (has (branch Γ) 0 (holds (n+1) (quoteNF p) (stack (Fin.snoc w t)))) at atNext
    rw [stack_snoc] at atNext
    exact nf_logical17 (n := n) (w := stack w) (p := quoteNF p) (x := tm t)
      (seen List.mem_cons_self) (tm_ok t) atNext

theorem translate {Γ : Context}
    (h : Ground.Derivation BoffaF.FO.nfTheory Γ) :
    Issued (closes 0 (branch Γ)) := by
  induction h with
  | clash hbad sub => exact initial hbad sub
  | @opposite Γ a h k =>
    exact nf_logical0 (x := atomCode a) (present h) (present k)
  | cut a _ _ ih ig => exact nf_logical1 (node_ok a) ih ig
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
        change Issued (closes 0 (push 0
          (holds (n+1) (quoteNF p) (stack (Fin.snoc w (.var i)))) (branch Γ))) at ih
        rw [stack_snoc] at ih
        exact nf_logical2 (n := n) (w := stack w) (i := i) (p := quoteNF p)
          (present neg) (branch_fresh Γ i fresh) ih
      | _ => cases hi

end Num.ReadNF

/-- Every finite-basis refutation yields a finite numerical derivation. -/
theorem embedNFBasis (h : Ground.Derivation BoffaF.FO.nfTheory []) :
    Derives Program.nfRules Program.nfGoal :=
  Num.ReadNF.translate h

/-- For full NF, transport inconsistency across the basis equivalence
and translate the resulting finite-basis derivation. -/
theorem embedNF (h : Ground.Derivation WeakBoffa.NFTheory []) :
    Derives Program.nfRules Program.nfGoal := by
  apply embedNFBasis
  by_contra safe
  exact (Program.nf_basis_correct.mp safe) h

end ProofCoding
