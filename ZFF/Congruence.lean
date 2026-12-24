import ZFF.BVZF

/-! Substitution of equal parameters below a forcing condition. -/
namespace ZFF.Force
variable {P : Type} [Site P]

def SameBelow (p : P) (s t : Truth P) : Prop := ∀ q, q ≤ p → (s q ↔ t q)

namespace SameBelow
variable {A : Type 1} {p : P} {s t s' t' : Truth P}

theorem at_self (e : SameBelow p s t) : s p ↔ t p := e p (Site.refl p)

theorem and (e : SameBelow p s t) (e' : SameBelow p s' t') :
    SameBelow p (s.and s') (t.and t') := fun q h => and_congr (e q h) (e' q h)

theorem imp (e : SameBelow p s t) (e' : SameBelow p s' t') :
    SameBelow p (s.imp s') (t.imp t') := by
  intro q h
  constructor
  · intro H r hr v
    have k := Site.trans hr h
    exact (e' r k).mp (H r hr ((e r k).mpr v))
  · intro H r hr v
    have k := Site.trans hr h
    exact (e' r k).mpr (H r hr ((e r k).mp v))

theorem iff (e : SameBelow p s t) (e' : SameBelow p s' t') :
    SameBelow p (s.iff s') (t.iff t') := (e.imp e').and (e'.imp e)

theorem neg (e : SameBelow p s t) : SameBelow p s.neg t.neg :=
  e.imp (fun _ _ => Iff.rfl)

theorem or (e : SameBelow p s t) (e' : SameBelow p s' t') :
    SameBelow p (s.or s') (t.or t') := by
  intro q h
  constructor <;> intro H r hr <;> obtain ⟨k,hk,v⟩ := H r hr <;>
    have l := Site.trans hk (Site.trans hr h)
  · exact ⟨k,hk,(or_congr (e k l) (e' k l)).mp v⟩
  · exact ⟨k,hk,(or_congr (e k l) (e' k l)).mpr v⟩

theorem all {f g : A → Truth P} (e : ∀ a, SameBelow p (f a) (g a)) :
    SameBelow p (Truth.all f) (Truth.all g) := fun q h => forall_congr' fun a => e a q h

theorem ex {f g : A → Truth P} (e : ∀ a, SameBelow p (f a) (g a)) :
    SameBelow p (Truth.ex f) (Truth.ex g) := by
  intro q h
  constructor <;> intro H r hr <;> obtain ⟨k,hk,x,v⟩ := H r hr <;>
    have l := Site.trans hk (Site.trans hr h)
  · exact ⟨k,hk,x,(e x k l).mp v⟩
  · exact ⟨k,hk,x,(e x k l).mpr v⟩

end SameBelow

namespace BV
variable {A : Type 1} (B : BV P A) {p : P}

def Agree (p : P) : {n : Nat} → Ctx A n → Ctx A n → Prop
  | 0, _, _ => True
  | _+1, x, y => B.eqv x.1 y.1 p ∧ Agree p x.2 y.2

theorem term_agree {n} {t : Ctx A n → A} (ht : Term n t)
    {x y : Ctx A n} (h : B.Agree p x y) : B.eqv (t x) (t y) p := by
  induction ht with
  | param a => exact B.refl _ a
  | here => exact h.1
  | up _ ih => exact ih h.2

theorem eqv_same {x y z w : A} (h : B.eqv x y p) (k : B.eqv z w p) :
    SameBelow p (B.eqv x z) (B.eqv y w) := by
  intro q hq
  have e := (B.eqv _ _).mono hq h
  have f := (B.eqv _ _).mono hq k
  exact ⟨fun l => B.trans _ _ _ _ (B.symm _ _ _ e) (B.trans _ _ _ _ l f),
    fun l => B.trans _ _ _ _ e (B.trans _ _ _ _ l (B.symm _ _ _ f))⟩

theorem mem_same {x y z w : A} (h : B.eqv x y p) (k : B.eqv z w p) :
    SameBelow p (B.mem x z) (B.mem y w) := by
  intro q hq
  have e := (B.eqv _ _).mono hq h
  have f := (B.eqv _ _).mono hq k
  exact ⟨B.mem_congr q _ _ _ _ e f,
    B.mem_congr q _ _ _ _ (B.symm _ _ _ e) (B.symm _ _ _ f)⟩

theorem pure_congr {n} {φ : Ctx A n → Truth P} (hφ : B.Pure n φ)
    {x y : Ctx A n} (h : B.Agree p x y) : SameBelow p (φ x) (φ y) := by
  induction hφ with
  | mem hx hy => exact B.mem_same (B.term_agree hx h) (B.term_agree hy h)
  | eq hx hy => exact B.eqv_same (B.term_agree hx h) (B.term_agree hy h)
  | and _ _ i j => exact (i h).and (j h)
  | or _ _ i j => exact (i h).or (j h)
  | imp _ _ i j => exact (i h).imp (j h)
  | iff _ _ i j => exact (i h).iff (j h)
  | neg _ i => exact (i h).neg
  | ex _ i => exact SameBelow.ex (fun a =>
      i (x := (a,x)) (y := (a,y)) ⟨B.refl p a,h⟩)
  | all _ i => exact SameBelow.all (fun a =>
      i (x := (a,x)) (y := (a,y)) ⟨B.refl p a,h⟩)

theorem congr_one {φ : A → Truth P} (hφ : B.Pure 1 (fun ρ => φ ρ.1))
    {x y : A} (h : B.eqv x y p) : φ x p ↔ φ y p :=
  (B.pure_congr hφ (x := (x, PUnit.unit)) (y := (y, PUnit.unit)) ⟨h,True.intro⟩).at_self

theorem congr_two {φ : A → A → Truth P} (hφ : B.Pure 2 (fun ρ => φ ρ.2.1 ρ.1))
    {x y z w : A} (h : B.eqv x y p) (k : B.eqv z w p) : φ x z p ↔ φ y w p :=
  (B.pure_congr hφ (x := (z,x,PUnit.unit)) (y := (w,y,PUnit.unit)) ⟨k,h,True.intro⟩).at_self

end BV
end ZFF.Force
