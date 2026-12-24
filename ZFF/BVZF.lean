import ZFF.Decisive

/-! The Boolean interpretation of the pure schemata. Variables and
parameters use the very same term judgments as the two-valued theory. -/
namespace ZFF.Force.BV
variable {P : Type} [Site P] {A : Type 1}

inductive Pure (B : BV P A) : (n : Nat) → (Ctx A n → Truth P) → Prop where
  | mem {n} {s t : Ctx A n → A} (hs : Term n s) (ht : Term n t) :
      Pure B n (fun ρ => B.mem (s ρ) (t ρ))
  | eq {n} {s t : Ctx A n → A} (hs : Term n s) (ht : Term n t) :
      Pure B n (fun ρ => B.eqv (s ρ) (t ρ))
  | and {n} {p q : Ctx A n → Truth P} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => (p ρ).and (q ρ))
  | or {n} {p q : Ctx A n → Truth P} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => (p ρ).or (q ρ))
  | imp {n} {p q : Ctx A n → Truth P} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => (p ρ).imp (q ρ))
  | iff {n} {p q : Ctx A n → Truth P} (hp : Pure B n p) (hq : Pure B n q) :
      Pure B n (fun ρ => (p ρ).iff (q ρ))
  | neg {n} {p : Ctx A n → Truth P} (hp : Pure B n p) :
      Pure B n (fun ρ => (p ρ).neg)
  | ex {n} {p : A → Ctx A n → Truth P}
      (hp : Pure B (n+1) (fun ρ => p ρ.1 ρ.2)) :
      Pure B n (fun ρ => Truth.ex (fun x => p x ρ))
  | all {n} {p : A → Ctx A n → Truth P}
      (hp : Pure B (n+1) (fun ρ => p ρ.1 ρ.2)) :
      Pure B n (fun ρ => Truth.all (fun x => p x ρ))

variable (B : BV P A)

def sub (a b : A) := Truth.all (fun x => (B.mem x a).imp (B.mem x b))
def pair (a b p : A) :=
  Truth.all (fun x => (B.mem x p).iff ((B.eqv x a).or (B.eqv x b)))
def overlap (a b : A) := Truth.ex (fun x => (B.mem x a).and (B.mem x b))

def functional (a : A) (φ : A → A → Truth P) : Truth P :=
  Truth.all fun x => (B.mem x a).imp
    (Truth.ex fun y => (φ x y).and (Truth.all fun z => (φ x z).imp (B.eqv z y)))

structure ZF : Prop where
  ext : ∀ x y, ((Truth.all fun z => (B.mem z x).iff (B.mem z y)).imp (B.eqv x y)) Site.top
  empty : (Truth.ex fun a => Truth.all fun x => (B.mem x a).neg) Site.top
  pair : ∀ a b, (Truth.ex fun p => B.pair a b p) Site.top
  union : ∀ a, (Truth.ex fun b => Truth.all fun y => (B.mem y b).iff
    (Truth.ex fun x => (B.mem x a).and (B.mem y x))) Site.top
  power : ∀ a, (Truth.ex fun b => Truth.all fun y => (B.mem y b).iff (B.sub y a)) Site.top
  infinity : (Truth.ex fun i =>
    (Truth.ex fun e => (B.mem e i).and (Truth.all fun x => (B.mem x e).neg)).and
      (Truth.all fun x => (B.mem x i).imp (Truth.ex fun y => (B.mem y i).and
        (Truth.all fun z => (B.mem z y).iff ((B.mem z x).or (B.eqv z x)))))) Site.top
  foundation : ∀ a, ((Truth.ex fun y => B.mem y a).imp
    (Truth.ex fun x => (B.mem x a).and (B.overlap x a).neg)) Site.top
  sep : ∀ (a : A) (φ : A → Truth P), B.Pure 1 (fun ρ => φ ρ.1) →
    (Truth.ex fun b => Truth.all fun x => (B.mem x b).iff ((B.mem x a).and (φ x))) Site.top
  repl : ∀ (a : A) (φ : A → A → Truth P), B.Pure 2 (fun ρ => φ ρ.2.1 ρ.1) →
    ((B.functional a φ).imp (Truth.ex fun b => Truth.all fun y =>
      (B.mem y b).iff (Truth.ex fun x => (B.mem x a).and (φ x y)))) Site.top

end ZFF.Force.BV
