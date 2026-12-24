import ZFF.Site
import ZFF.Filter

/-!
Scheduling all small families of dense requirements.

First build a partial selection with one compatible condition for each
request. A fixed point of the inflationary operation adding one request
is total. Then take a sequence of simultaneous decisions on larger and
larger lists of names, and one lower bound for the whole sequence.
-/
namespace ZFF.Force

universe u

/-- A lower bound exists for each pairwise compatible family whose index
type embeds in L. No linear ordering of the indices is required. -/
def ClosedSite (P : Type) [Site P] (L : Type) : Prop :=
  ∀ (I : Type) (f : I → P) (index : I → L), Function.Injective index →
    (∀ i j, ∃ r, r ≤ f i ∧ r ≤ f j) → ∃ p, ∀ i, p ≤ f i

variable {P L I : Type} [Site P] {A : Type u}

namespace Selection

open ZFF.Increasing

variable {p : P} {D : I → P → Prop}

structure Good (p : P) (D : I → P → Prop) (R : I × P → Prop) : Prop where
  one : ∀ x y, R x → R y → x.1 = y.1 → x = y
  sound : ∀ x, R x → x.2 ≤ p ∧ D x.1 x.2
  fits : ∀ x y, R x → R y → ∃ r, r ≤ x.2 ∧ r ≤ y.2

theorem good_join (s : (I × P → Prop) → Prop) (hc : Chain s)
    (hs : ∀ x, s x → Good p D x) : Good p D (join s) := by
  constructor
  · rintro x y ⟨R,hr,hx⟩ ⟨S,hs',hy⟩ he
    rcases hc R S hr hs' with h | h
    · exact (hs S hs').one x y (h x hx) hy he
    · exact (hs R hr).one x y hx (h y hy) he
  · rintro x ⟨R,hr,hx⟩
    exact (hs R hr).sound x hx
  · rintro x y ⟨R,hr,hx⟩ ⟨S,hs',hy⟩
    rcases hc R S hr hs' with h | h
    · exact (hs S hs').fits x y (h x hx) hy
    · exact (hs R hr).fits x y hx (h y hy)

/-- At most one entry per index, so the family remains small. -/
theorem lower (cl : ClosedSite P L) (index : I → L) (inj : Function.Injective index)
    {R : I × P → Prop} (h : Good p D R) :
    ∃ q, q ≤ p ∧ ∀ x, R x → q ≤ x.2 := by
  by_cases occupied : ∃ x, R x
  · obtain ⟨x,hx⟩ := occupied
    obtain ⟨q,hq⟩ := cl (Subtype R) (fun z => z.val.2) (fun z => index z.val.1)
      (fun a b he => Subtype.ext (h.one _ _ a.property b.property (inj he)))
      (fun a b => h.fits _ _ a.property b.property)
    exact ⟨q, Site.trans (hq ⟨x,hx⟩) (h.sound x hx).1, fun y hy => hq ⟨y,hy⟩⟩
  · exact ⟨p, Site.refl p, fun x hx => False.elim (occupied ⟨x,hx⟩)⟩

def Complete (R : I × P → Prop) : Prop := ∀ i, ∃ q, R (i,q)

theorem step (cl : ClosedSite P L) (index : I → L) (inj : Function.Injective index)
    (D : I → P → Prop) (dense : ∀ i p, ∃ q, q ≤ p ∧ D i q)
    (p : P) (R : I × P → Prop) :
    ∃ S, Below R S ∧ (Good p D R → Good p D S ∧ (Below S R → Complete R)) := by
  by_cases hr : Good p D R
  · by_cases all : Complete R
    · exact ⟨R, .refl R, fun _ => ⟨hr,fun _ => all⟩⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp all
    obtain ⟨q,hq,hl⟩ := lower cl index inj hr
    obtain ⟨r,hrq,hri⟩ := dense i q
    have fresh (x : I × P) (hx : R x) : x.1 ≠ i := by
      intro he
      exact hi ⟨x.2, by rw [← he]; exact hx⟩
    let S := fun x => R x ∨ x = (i,r)
    refine ⟨S, fun _ hx => .inl hx, fun _ => ⟨?_, ?_⟩⟩
    · constructor
      · rintro x y (hx|rfl) (hy|rfl) eq
        · exact hr.one _ _ hx hy eq
        · exact False.elim (fresh x hx eq)
        · exact False.elim (fresh y hy eq.symm)
        · rfl
      · rintro x (hx|rfl)
        · exact hr.sound x hx
        · exact ⟨Site.trans hrq hq,hri⟩
      · rintro x y (hx|rfl) (hy|rfl)
        · exact hr.fits x y hx hy
        · exact ⟨r, Site.trans hrq (hl _ hx), Site.refl _⟩
        · exact ⟨r, Site.refl _, Site.trans hrq (hl _ hy)⟩
        · exact ⟨r, Site.refl _, Site.refl _⟩
    · intro hs
      exact False.elim (hi ⟨r, hs _ (.inr rfl)⟩)
  · exact ⟨R,.refl R,fun h => False.elim (hr h)⟩

end Selection

/-- A common condition meets all members of a small family of dense open sets. -/
theorem meetDense (cl : ClosedSite P L) (index : I → L) (inj : Function.Injective index)
    (D : I → P → Prop) (mono : ∀ i p q, q ≤ p → D i p → D i q)
    (dense : ∀ i p, ∃ q, q ≤ p ∧ D i q) (p : P) :
    ∃ q, q ≤ p ∧ ∀ i, D i q := by
  let base : I × P → Prop := fun _ => False
  have start : Selection.Good p D base :=
    ⟨fun _ _ h => False.elim h,fun _ h => False.elim h,fun _ _ h => False.elim h⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (Selection.step cl index inj D dense p)
  have good : ∀ R, Increasing.Built base f R → Selection.Good p D R := by
    intro R hR
    induction hR with
    | base => exact start
    | @step R _ ih => exact ((hf R).2 ih).1
    | limit s _ hc _ ih => exact Selection.good_join s hc ih
  obtain ⟨R,hr,fix⟩ := Increasing.fixed base f (fun x => (hf x).1)
  have h := good R hr
  obtain ⟨q,hq,hl⟩ := Selection.lower cl index inj h
  refine ⟨q,hq,fun i => ?_⟩
  obtain ⟨r,hi⟩ := ((hf R).2 h).2 fix i
  exact mono i r q (hl _ hi) (h.sound _ hi).2

/-- Decide an entire small family of atomic or compound truth values. -/
theorem decideAll (cl : ClosedSite P L) (index : I → L) (inj : Function.Injective index)
    (T : I → Truth P) (p : P) : ∃ q, q ≤ p ∧ ∀ y, T y q ∨ (T y).neg q :=
  meetDense cl index inj (fun i q => T i q ∨ (T i).neg q)
    (fun i _ _ h k => k.imp ((T i).mono h) ((T i).neg.mono h))
    (fun i => (T i).decide) p

namespace Scheduling

variable (pair : L × L → L) (nn : Nat → L)

def tape : List L → L
  | [] => pair (nn 0, nn 0)
  | x::xs => pair (nn 1, pair (x, tape xs))

theorem tape_inj (hi : Function.Injective pair) (hn : Function.Injective nn) :
    Function.Injective (tape pair nn) := by
  intro xs ys e
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [tape,tape] at e
      exact False.elim (Nat.zero_ne_one (hn (congrArg Prod.fst (hi e))))
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [tape,tape] at e
      exact False.elim (Nat.zero_ne_one (hn (congrArg Prod.fst (hi e)).symm))
    | cons y ys =>
      rw [tape,tape] at e
      have h : (x, tape pair nn xs) = (y, tape pair nn ys) :=
        hi (congrArg Prod.snd (hi e))
      have hx : x = y := congrArg Prod.fst h
      rw [hx, ih (congrArg Prod.snd h)]

def index (i : L × List L) := pair (i.1, tape pair nn i.2)

theorem index_inj (hi : Function.Injective pair) (hn : Function.Injective nn) :
    Function.Injective (index pair nn) := by
  intro i j heq
  have eq := congrArg Prod.fst (hi heq)
  exact Prod.ext eq
    (tape_inj pair nn hi hn (congrArg Prod.snd (hi heq)))

/-- A single array can contain both its previous contents and the next
list of answers. -/
theorem merge (hi : Function.Injective pair) (hn : Function.Injective nn)
    (a b : L → A) : ∃ c : L → A, (∀ i, ∃ j, c j = a i) ∧ (∀ i, ∃ j, c j = b i) := by
  classical
  let slot : Bool × L → L := fun t => pair (nn (if t.1 then 1 else 0), t.2)
  have inj : Function.Injective slot := by
    rintro ⟨e,i⟩ ⟨f,j⟩ he
    have h := hi he
    have h₁ := hn (congrArg Prod.fst h)
    have h₂ : i = j := congrArg Prod.snd h
    subst j
    cases e <;> cases f <;> simp_all
  let read := fun t : Bool × L => if t.1 then b t.2 else a t.2
  let c := fun i => if h : ∃ t, slot t = i then read (Classical.choose h) else a i
  have eq (t : Bool × L) : c (slot t) = read t := by
    have h : ∃ u, slot u = slot t := ⟨t,rfl⟩
    unfold c
    rw [dite_eq_left h, inj (Classical.choose_spec h)]
  exact ⟨c,fun i => ⟨_,eq (false,i)⟩, fun i => ⟨_,eq (true,i)⟩⟩

theorem extendAnswers {J : Type} (idx : J → L) (hi : Function.Injective idx)
    (seed : L → A) (ans : J → A) : ∃ b : L → A, ∀ j, b (idx j) = ans j := by
  classical
  let b := fun i => if h : ∃ t, idx t = i then ans (Classical.choose h) else seed i
  refine ⟨b,fun j => ?_⟩
  have h : ∃ u, idx u = idx j := ⟨j,rfl⟩
  unfold b
  rw [dite_eq_left h, hi (Classical.choose_spec h)]

structure Stage (P L : Type) (A : Type u) where
  cond : P
  row : L → A

variable (task : L → List A → P → A → Prop)

def Step (s t : Stage P L A) : Prop :=
  t.cond ≤ s.cond ∧ (∀ i, ∃ j, t.row j = s.row i) ∧
  ∀ n (l : List L), ∃ j, task n (l.map s.row) t.cond (t.row j)

theorem advance (cl : ClosedSite P L) (hi : Function.Injective pair) (hn : Function.Injective nn)
    (mono : ∀ n l p q y, q ≤ p → task n l p y → task n l q y)
    (dense : ∀ n l p, ∃ q, q ≤ p ∧ ∃ y, task n l q y)
    (s : Stage P L A) : ∃ t, Step task s t := by
  let D := fun (i : L × List L) (p : P) => ∃ y, task i.1 (i.2.map s.row) p y
  have hm : ∀ i p q, q ≤ p → D i p → D i q :=
    fun i p q h ⟨y,hy⟩ => ⟨y, mono _ _ p q y h hy⟩
  have idx := index_inj pair nn hi hn
  obtain ⟨q,hq,hd⟩ := meetDense cl _ idx D hm (fun i => dense i.1 (i.2.map s.row)) s.cond
  obtain ⟨ans,ha⟩ := Classical.axiomOfChoice hd
  obtain ⟨b,hb⟩ := extendAnswers _ idx s.row ans
  obtain ⟨c,hc,hcb⟩ := merge pair nn hi hn s.row b
  refine ⟨⟨q,c⟩,hq,hc,fun n l => ?_⟩
  obtain ⟨j,hj⟩ := hcb (index pair nn (n,l))
  refine ⟨j,?_⟩
  change task n (l.map s.row) q (c j)
  rw [hj,hb]
  exact ha (n,l)

variable {task}

def inside (s : Nat → Stage P L A) (x : A) : Prop := ∃ n i, (s n).row i = x

theorem monotone {s : Nat → Stage P L A} (h : ∀ n, Step task (s n) (s (n+1)))
    {i j : Nat} (le : i ≤ j) :
    (s j).cond ≤ (s i).cond ∧ ∀ x, ∃ y, (s j).row y = (s i).row x := by
  induction le with
  | refl => exact ⟨Site.refl _, fun x => ⟨x,rfl⟩⟩
  | @step j _ ih =>
    refine ⟨Site.trans (h j).1 ih.1,fun x => ?_⟩
    obtain ⟨y,hy⟩ := ih.2 x
    obtain ⟨z,hz⟩ := (h j).2.1 y
    exact ⟨z,hz.trans hy⟩

theorem laterList {s : Nat → Stage P L A} (h : ∀ n, Step task (s n) (s (n+1)))
    {i j : Nat} (le : i ≤ j) (l : List L) :
    ∃ k : List L, k.map (s j).row = l.map (s i).row := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (monotone h le).2
  refine ⟨l.map f,?_⟩
  rw [List.map_map,show (s j).row ∘ f = (s i).row from funext hf]

theorem collect {s : Nat → Stage P L A} (h : ∀ n, Step task (s n) (s (n+1)))
    (l : List A) (hl : ∀ x ∈ l, inside s x) : ∃ i k, List.map (s i).row k = l := by
  induction l with
  | nil => exact ⟨0,[],rfl⟩
  | cons x l ih =>
    obtain ⟨i,a,ha⟩ := hl x (by simp)
    obtain ⟨j,b,hb⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    obtain ⟨u,hu⟩ := (monotone h (i:=i) (j:=i+j) (by omega)).2 a
    obtain ⟨v,hv⟩ := laterList h (i:=j) (j:=i+j) (by omega) b
    exact ⟨i+j,u::v,by rw [List.map_cons,hu,ha,hv,hb]⟩

end Scheduling

open Scheduling

/-- Obtain a single condition and a carrier containing all seeds, closed
under witnesses for every task on every finite tuple in the carrier. -/
theorem scheduleBelow (cl : ClosedSite P L)
    (pair : L × L → L) (hi : Function.Injective pair)
    (nn : Nat → L) (hn : Function.Injective nn) (seed : L → A)
    (task : L → List A → P → A → Prop)
    (mono : ∀ n l p q y, q ≤ p → task n l p y → task n l q y)
    (dense : ∀ n l p, ∃ q, q ≤ p ∧ ∃ y, task n l q y) (p : P) :
    ∃ (q : P) (carrier : A → Prop), q ≤ p ∧ (∀ i, carrier (seed i)) ∧
      ∀ n l, (∀ x ∈ l, carrier x) → ∃ y, carrier y ∧ task n l q y := by
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (advance pair nn task cl hi hn mono dense)
  let s : Nat → Stage P L A := Nat.rec ⟨p,seed⟩ (fun _ x => f x)
  have step : ∀ n, Step task (s n) (s (n+1)) := fun n => hf (s n)
  have fit (i j : Nat) : ∃ r, r ≤ (s i).cond ∧ r ≤ (s j).cond :=
    ⟨(s (i+j)).cond, (monotone step (by omega : i ≤ i+j)).1,
      (monotone step (by omega : j ≤ i+j)).1⟩
  obtain ⟨q,hq⟩ := cl Nat (fun i => (s i).cond) nn hn fit
  refine ⟨q, inside s, hq 0, fun i => ⟨0,i,rfl⟩, ?_⟩
  intro n l hl
  obtain ⟨i,k,rfl⟩ := collect step l hl
  obtain ⟨j,hj⟩ := (step i).2.2 n k
  exact ⟨(s (i+1)).row j, ⟨i+1,j,rfl⟩, mono _ _ _ _ _ (hq (i+1)) hj⟩

theorem schedule (cl : ClosedSite P L)
    (pair : L × L → L) (hi : Function.Injective pair)
    (nn : Nat → L) (hn : Function.Injective nn) (seed : L → A)
    (task : L → List A → P → A → Prop)
    (mono : ∀ n l p q y, q ≤ p → task n l p y → task n l q y)
    (dense : ∀ n l p, ∃ q, q ≤ p ∧ ∃ y, task n l q y) :
    ∃ (q : P) (carrier : A → Prop), (∀ i, carrier (seed i)) ∧
      ∀ n l, (∀ x ∈ l, carrier x) → ∃ y, carrier y ∧ task n l q y := by
  obtain ⟨q,c,_,hs,hw⟩ := scheduleBelow cl pair hi nn hn seed task mono dense Site.top
  exact ⟨q,c,hs,hw⟩

end ZFF.Force
