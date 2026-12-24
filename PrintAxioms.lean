import Axioms

/-!
# Print the axioms in ordinary notation

The input is the actual formulas belonging to the theories Mac, MacF and NF.
Nothing about an axiom is typed by hand here except its title and the
letters used for its bound variables.
Run with: lake env lean --run PrintAxioms.lean > axioms.html
-/

open StrictHomogeneity StrictHomogeneity.BoundedBoffa FirstOrder Language

namespace PrintAxioms

inductive Tm | var (i : ℕ) | S
  deriving BEq
/-- The primitive formulas; variable i is the one bound by quantifier i. -/
inductive R
  | bot | eq (a b : Tm) | mem (a b : Tm) | link (a b : Tm) | imp (p q : R) | all (i : ℕ) (p : R)
  deriving BEq, Inhabited

def nfTm {n : ℕ} : WeakBoffa.NFLanguage.Term (Empty ⊕ Fin n) → Tm
  | .var (.inr i) => .var i
  | .func f _ => nomatch f
def readNF : {n : ℕ} → WeakBoffa.NFLanguage.BoundedFormula Empty n → R
  | _, .falsum => .bot
  | _, .equal a b => .eq (nfTm a) (nfTm b)
  | _, .rel RelationSymbol.membership ts => .mem (nfTm (ts 0)) (nfTm (ts 1))
  | _, .imp p q => .imp (readNF p) (readNF q)
  | n, .all p => .all n (readNF p)

def fTm {n : ℕ} : (BoffaF.FO.L true).Term (Empty ⊕ Fin n) → Tm
  | .var (.inr i) => .var i
  | .func BoffaF.FO.Fn.atoms _ => .S
def readF : {n : ℕ} → (BoffaF.FO.L true).BoundedFormula Empty n → R
  | _, .falsum => .bot
  | _, .equal a b => .eq (fTm a) (fTm b)
  | _, .rel BoffaF.FO.Rel.member ts => .mem (fTm (ts 0)) (fTm (ts 1))
  | _, .rel BoffaF.FO.Rel.link ts => .link (fTm (ts 0)) (fTm (ts 1))
  | _, .imp p q => .imp (readF p) (readF q)
  | n, .all p => .all n (readF p)

/-! Recognize the usual connectives, which abbreviate → and ∀ and ⊥. -/
def R.ex? : R → Option (ℕ × R)
  | .imp (.all i (.imp p .bot)) .bot => some (i, p)
  | _ => none
def R.and? : R → Option (R × R)
  | .imp (.imp p (.imp q .bot)) .bot => some (p, q)
  | _ => none
def R.iff? (r : R) : Option (R × R) :=
  match r.and? with
  | some (.imp a b, .imp c d) => if a == d && b == c then some (a, b) else none
  | _ => none
def R.or? : R → Option (R × R)
  | .imp (.imp _ .bot) .bot => none
  | .imp (.imp p .bot) q =>
    -- a conjunction or ∃ on the left stays an implication
    if (R.and? (.imp p .bot)).isSome || (R.ex? (.imp p .bot)).isSome then none else some (p, q)
  | _ => none

/-! Recognize ⊆, ⊊, pairs, ∅, ⋃ and the power set. -/
def R.sub? : R → Option (Tm × Tm)
  | .all i (.imp (.mem x a) (.mem y b)) =>
    if x == .var i && y == .var i && a != .var i && b != .var i then some (a, b) else none
  | _ => none
def R.psub? (r : R) : Option (Tm × Tm) :=
  match r.and? with
  | some (p, .imp q .bot) => match p.sub?, q.sub? with
    | some (a, b), some (c, d) => if a == d && b == c then some (a, b) else none
    | _, _ => none
  | _ => none
def R.pair? : R → Option (Tm × Tm × Tm)
  | .all i p => match p.iff? with
    | some (.mem x u, q) => match q.or? with
      | some (.eq y a, .eq z b) =>
        if x == .var i && y == .var i && z == .var i then some (u, a, b) else none
      | _ => none
    | _ => none
  | _ => none
def R.empty? : R → Option Tm
  | .all i (.imp (.mem x a) .bot) => if x == .var i then some a else none
  | _ => none
def R.pow? : R → Option (Tm × Tm)
  | .all i p => match p.iff? with
    | some (.mem x b, q) => match q.sub? with
      | some (y, a) => if x == .var i && y == .var i then some (b, a) else none
      | _ => none
    | _ => none
  | _ => none
def R.union? : R → Option (Tm × Tm)
  | .all i p => match p.iff? with
    | some (.mem x r, q) => match q.ex? with
      | some (j, q) => match q.and? with
        | some (.mem v a, .mem y w) =>
          if x == .var i && y == .var i && v == .var j && w == .var j then some (r, a) else none
        | _ => none
      | _ => none
    | _ => none
  | _ => none

/-- A sample formula standing for an arbitrary φ with two parameters. -/
def sample : Fml Empty 3 := .imp (.equal (.var 0) (.var 1)) (.equal (.var 1) (.var 2))

structure Style where
  names : List String
  /-- 0: only ∈ and =. 1: also ⊆ and {x,y}. 2: also ∅, ⋃, power set. -/
  level : ℕ := 1
  scheme : Bool := false

def Style.tm (s : Style) : Tm → String
  | .S => "S"
  | .var i => s!"<i>{s.names.getD i s!"x{i}"}</i>"

/-- Returns the text and its kind: 0 needs no brackets, 1 is joined by a
connective, 2 starts with a quantifier. -/
partial def R.show (s : Style) (r : R) : String × ℕ := Id.run do
  let t := s.tm
  let br (q : R) := let (a, k) := q.show s; if k ≠ 0 then s!"({a})" else a
  let body (q : R) := let (a, k) := q.show s; if k = 1 then s!"({a})" else a
  if s.scheme then
    if let .imp (.eq a b) (.eq c d) := r then
      if b == c then return (s!"<b>φ</b>({t d}, {t a}, {t b})", 0)
  if s.level ≥ 2 then
    if let some a := r.empty? then return (s!"{t a} = ∅", 0)
    if let some (i, .mem x a) := r.ex? then
      if x == .var i && a != .var i then return (s!"{t a} ≠ ∅", 0)
    if let some (b, a) := r.pow? then return (s!"{t b} = P({t a})", 0)
    if let some (b, a) := r.union? then return (s!"{t b} = ⋃{t a}", 0)
  if s.level ≥ 1 then
    if let some (a, b) := r.psub? then return (s!"{t a} ⊊ {t b}", 0)
    if let some (a, b) := r.sub? then return (s!"{t a} ⊆ {t b}", 0)
    if let some (u, a, b) := r.pair? then return ("" ++ t u ++ " = {" ++ t a ++ ", " ++ t b ++ "}", 0)
  if let some (a, b) := r.iff? then return (s!"{br a} ↔ {br b}", 1)
  if let some (i, p) := r.ex? then
    if let some (.mem x a, q) := p.and? then
      if x == .var i && a != .var i then return (s!"∃{t x}∈{t a} {body q}", 2)
    return (s!"∃{t (.var i)} {body p}", 2)
  if (r.and?).isSome then
    let rec parts (r : R) : List R :=
      if (r.iff?).isSome || (s.level ≥ 1 && (r.psub?).isSome) then [r] else
      match r.and? with
      | some (a, b) => a :: parts b
      | none => [r]
    return (" ∧ ".intercalate ((parts r).map br), 1)
  if let some (a, b) := r.or? then return (s!"{br a} ∨ {br b}", 1)
  match r with
  | .bot => return ("⊥", 0)
  | .eq a b => return (s!"{t a} = {t b}", 0)
  | .mem a b => return (s!"{t a} ∈ {t b}", 0)
  | .link a b => return (s!"F({t a}, {t b})", 0)
  | .imp (.eq a b) .bot => return (s!"{t a} ≠ {t b}", 0)
  | .imp (.mem a b) .bot => return (s!"{t a} ∉ {t b}", 0)
  | .imp p .bot => return (s!"¬{br p}", 0)
  | .imp p q => return (s!"{br p} → {br q}", 1)
  | .all i p =>
    if let .imp (.mem x a) q := p then
      if q != .bot && x == .var i && a != .var i then return (s!"∀{t x}∈{t a} {body q}", 2)
    return (s!"∀{t (.var i)} {body p}", 2)

def R.text (r : R) (names : String) (level : ℕ := 1) (scheme := false) : String :=
  (r.show ⟨names.splitOn " ", level, scheme⟩).1

partial def R.conj (r : R) : List R :=
  match r.and? with
  | some (a, b) => a :: b.conj
  | none => [r]

def pureAx (φ : Fml Empty 0) : R := readNF (WeakBoffa.nfFormula φ)

/-- Title, formula, variable names in order of quantification. -/
def macAxioms : List (String × Fml Empty 0 × String) := [
  ("Extensionality", extensionalitySentence, "a b x"),
  ("Empty Set", emptySentence, "a x"),
  ("Pairing", DefinableMaps.pairingSentence, "a b c x"),
  ("Union", CoherentTagged.unionSentence, "a b x y"),
  ("Power Set", powerSetSentence, "a p z x"),
  ("Infinity", ExactZF.infinitySentence, "a x y z"),
  ("Foundation", DefinableMaps.foundationSentence, "a y z"),
  ("Transitive Containment", MacLane.transitiveContainmentSentence, "a t z x"),
  ("Rank", MacLane.rankSentence, "x r H A B s u v")]

/-- The nine sentences above and the Separation scheme are all of Mac. -/
theorem mac_complete (φ : Fml Empty 0) : MacLane.BaseAxiom φ ↔
    (φ ∈ macAxioms.map fun t => t.2.1) ∨
      ∃ n, ∃ ψ : Fml Empty (n+1), Delta0 ψ ∧ φ = separationSentence ψ := by
  constructor
  · intro h
    cases h with
    | separation n ψ h => exact .inr ⟨n, ψ, h, rfl⟩
    | _ => left; simp [macAxioms]
  · rintro (h | ⟨n, ψ, h, rfl⟩)
    · simp only [macAxioms, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [.ext, .empty, .pair, .union, .power, .infinity, .foundation, .transitive, .rank]
    · exact .separation n ψ h

/-! Examples printed below really belong to the schemes. -/
def universal : Fml Empty 1 := .equal (.var 0) (.var 0)
def complement : Fml Empty 2 := .neg (.mem (.var 1) (.var 0))
example : WeakBoffa.nfFormula (WeakBoffa.compSentence universal) ∈ WeakBoffa.NFTheory :=
  ⟨_, .comp universal ⟨fun _ => 0, rfl⟩, rfl⟩
example : WeakBoffa.nfFormula (WeakBoffa.compSentence complement) ∈ WeakBoffa.NFTheory :=
  ⟨_, .comp complement ⟨![1, 0], ⟨rfl, trivial⟩⟩, rfl⟩
example : WeakBoffa.nfFormula (separationSentence complement) ∈ ExactMac.Mac :=
  ⟨_, .separation 1 complement (Delta0.neg (.mem _ _)), rfl⟩

def row (a b : String) := s!"<tr><td>{a}<td>{b}</tr>\n"
def sevenNames := [("D", "x y"), ("CD", "x y z"), ("I", "x y u v"), ("Surj", "y x z"),
  ("U", "A B z a y"), ("UC", "A D C c a b u v w x y z t"), ("UIRS", "J c w a b u v t")]

end PrintAxioms
open PrintAxioms

def main : IO Unit := do
  let sep (k : String → String) := k ((pureAx (separationSentence sample)).text "p q a b x" 1 true)
  let comp := (pureAx (WeakBoffa.compSentence sample)).text "p q a x" 1 true
  for (n, φ, _) in macAxioms do
    unless readF (BoffaF.FO.translate φ) == pureAx φ do throw (IO.userError s!"{n} differs in MacF")
  unless readF (BoffaF.FO.translate (separationSentence sample)) == pureAx (separationSentence sample) do
    throw (IO.userError "Separation differs in MacF")
  let seven := (readF BoffaF.FO.sevenAx).conj
  unless seven.length == 7 do throw (IO.userError s!"expected 7 clauses, found {seven.length}")
  IO.println "<!--MAC-->"
  for (n, φ, v) in macAxioms do
    if n == "Rank" then IO.print (row "Bounded Separation" (sep id))
    else IO.print (row n ((pureAx φ).text v (if n == "Infinity" then 2 else 1)))
  let rank := pureAx MacLane.rankSentence
  let v := "x r H A B s u"
  IO.print (row "Rank" (rank.text v 2))
  IO.println "<!--HIER-->"
  let some h := (do
    let .all _ p := rank | none
    let (_, p) ← p.ex?
    let (p, _) ← p.and?
    let (_, p) ← p.ex?
    let (p, _) ← p.and?
    pure p) | throw (IO.userError "unexpected form of Rank")
  for c in h.conj do IO.println s!"<li>{c.text v 2}</li>"
  IO.println "<!--SEVEN-->"
  for (c, n, v) in seven.zip sevenNames do IO.print (row n (c.text v 1))
  IO.println "<!--NF-->"
  IO.print (row "Extensionality" ((pureAx extensionalitySentence).text "a b x"))
  IO.print (row "Stratified Comprehension" comp)
  IO.println "<!--EX-->"
  IO.print (row "Separation, φ is x ∉ p" ((pureAx (separationSentence complement)).text "p a b x"))
  IO.print (row "Comprehension, φ is x = x" ((pureAx (WeakBoffa.compSentence universal)).text "a x"))
  IO.print (row "Comprehension, φ is x ∉ p" ((pureAx (WeakBoffa.compSentence complement)).text "p a x"))
  IO.println "<!--RAW-->"
  for (n, φ, v) in macAxioms do IO.print (row n ((pureAx φ).text v 0))
  for (c, n, v) in seven.zip sevenNames do IO.print (row n (c.text v 0))
