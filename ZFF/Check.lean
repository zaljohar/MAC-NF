import ZFF.Symmetry
import ZFF.Filter

/-!
Fixed, pairwise separated names indexed by an arbitrary small label set.

At an extension step the new name gathers all earlier names at the top
condition. It differs from every earlier name at every condition because
self-membership is impossible in the tree of names.
-/

namespace ZFF.Force
variable {P K : Type} [Site P]

theorem Name.noSelfHit (x : Name P) (p : P) : ¬ Name.mem x x p := by
  induction x generalizing p with
  | node I c k ih =>
    intro h
    obtain ⟨q,hq,i,_,e⟩ := Name.mem_iff.mp h p (Site.refl p)
    exact ih i q ((Name.mem_congr e e).mp ((Name.mem _ _).mono hq h))

namespace PureLabels
open ZFF.Increasing

structure Good (S : System P) (R : K × Name P → Prop) : Prop where
  func : ∀ x y, R x → R y → x.1 = y.1 → x.2 = y.2
  sep : ∀ x y, R x → R y → ∀ p, Name.eqv x.2 y.2 p → x.1 = y.1
  fixed : ∀ x, R x → ∀ s : Iso P, Name.map s.f x.2 = x.2
  hs : ∀ x, R x → S.good x.2

variable {S : System P}

theorem good_join (s : (K × Name P → Prop) → Prop) (hc : Chain s)
    (hs : ∀ x, s x → Good S x) : Good S (join s) := by
  constructor
  · rintro x y ⟨R,hr,hx⟩ ⟨T,ht,hy⟩ he
    rcases hc R T hr ht with h|h
    · exact (hs T ht).func x y (h x hx) hy he
    · exact (hs R hr).func x y hx (h y hy) he
  · rintro x y ⟨R,hr,hx⟩ ⟨T,ht,hy⟩ p he
    rcases hc R T hr ht with h|h
    · exact (hs T ht).sep x y (h x hx) hy p he
    · exact (hs R hr).sep x y hx (h y hy) p he
  · rintro x ⟨R,hr,hx⟩
    exact (hs R hr).fixed x hx
  · rintro x ⟨R,hr,hx⟩
    exact (hs R hr).hs x hx

def Done (R : K × Name P → Prop) : Prop := ∀ i, ∃ x, R (i,x)

theorem fresh {R : K × Name P → Prop} (h : Good S R) :
    ∃ y, (∀ s : Iso P, Name.map s.f y = y) ∧ S.good y ∧
      ∀ a, R a → ∀ p, ¬ Name.eqv a.2 y p := by
  let I := {i : K // ∃ x, R (i,x)}
  let f : I → Name P := fun i => Classical.choose i.property
  have hf : ∀ i : I, R (i.val, f i) := fun i => Classical.choose_spec i.property
  let y := Name.node I (fun _ => Site.top) f
  have fixed (s : Iso P) : Name.map s.f y = y := by
    unfold y
    rw [Name.map]
    congr 1
    · exact funext fun _ => s.top
    · exact funext fun i => h.fixed _ (hf i) s
  refine ⟨y,fixed,?_,?_⟩
  · apply (S.good_iff y).mpr
    refine ⟨S.upward S.full ?_, fun i => h.hs _ (hf i)⟩
    intro g _ p
    rw [fixed]
    exact Name.refl y p
  · rintro ⟨k,x⟩ hx p he
    let i : I := ⟨k,x,hx⟩
    have eq : f i = x := h.func _ _ (hf i) hx rfl
    have hm : Name.mem (f i) y p := Name.kid_mem y i (Site.le_top p)
    rw [eq] at hm
    exact Name.noSelfHit y p ((Name.mem_congr he (Name.refl y p)).mp hm)

theorem advance (S : System P) (R : K × Name P → Prop) :
    ∃ T, Below R T ∧ (Good S R → Good S T ∧ (Below T R → Done R)) := by
  by_cases h : Good S R
  · by_cases done : Done R
    · exact ⟨R,.refl _,fun _ => ⟨h, fun _ => done⟩⟩
    obtain ⟨i,hi⟩ := Classical.not_forall.mp done
    obtain ⟨y,fixed,hs,sep⟩ := fresh h
    have ne (x : K × Name P) (hx : R x) : x.1 ≠ i := by
      intro e
      exact hi ⟨x.2, by rw [← e]; exact hx⟩
    let T := fun x => R x ∨ x = (i,y)
    refine ⟨T,fun _ hx => .inl hx,fun _ => ⟨?_,?_⟩⟩
    · constructor
      · rintro a b (ha|rfl) (hb|rfl) eq
        · exact h.func a b ha hb eq
        · exact False.elim (ne a ha eq)
        · exact False.elim (ne b hb eq.symm)
        · rfl
      · rintro a b (ha|rfl) (hb|rfl) p eq
        · exact h.sep a b ha hb p eq
        · exact False.elim (sep a ha p eq)
        · exact False.elim (sep b hb p (Name.symm eq))
        · rfl
      · rintro a (ha|rfl)
        · exact h.fixed a ha
        · exact fixed
      · rintro a (ha|rfl)
        · exact h.hs a ha
        · exact hs
    · exact fun le => False.elim (hi ⟨y,le _ (.inr rfl)⟩)
  · exact ⟨R,.refl _,fun h' => False.elim (h h')⟩

end PureLabels

theorem checkLabels (S : System P) (K : Type) :
    ∃ c : K → Name P, (∀ s : Iso P, ∀ k, Name.map s.f (c k) = c k) ∧
      (∀ i j p, Name.eqv (c i) (c j) p → i = j) ∧ ∀ k, S.good (c k) := by
  let b : K × Name P → Prop := fun _ => False
  have start : PureLabels.Good S b :=
    ⟨fun _ _ h => False.elim h, fun _ _ h => False.elim h,
     fun _ h => False.elim h, fun _ h => False.elim h⟩
  obtain ⟨f,hf⟩ := Classical.axiomOfChoice (PureLabels.advance (K:=K) S)
  have good : ∀ R, Increasing.Built b f R → PureLabels.Good S R := by
    intro R h
    induction h with
    | base => exact start
    | @step R _ ih => exact ((hf R).2 ih).1
    | limit s _ hc _ ih => exact PureLabels.good_join s hc ih
  obtain ⟨R,hR,fix⟩ := Increasing.fixed b f (fun x => (hf x).1)
  have h := good R hR
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice (((hf R).2 h).2 fix)
  exact ⟨c, fun s k => h.fixed _ (hc k) s, fun i j => h.sep _ _ (hc i) (hc j),
    fun k => h.hs _ (hc k)⟩

end ZFF.Force
