import BoffaF.CompilerBase

namespace BoffaF
open FiveAxiomBasis DirectCompiler DirectStratification

namespace NF
variable (M : NF)

/-- A binary predicate with prescribed types for its free variables. -/
def Rel (m n : ℕ) (R : M.A → M.A → Prop) : Prop :=
  ∀ i j, level i = m → level j = n → M.Definable (fun ρ => R (ρ i) (ρ j))

namespace Rel
variable {M} {m n k : ℕ} {R S : M.A → M.A → Prop}

theorem congr (h : M.Rel m n R) (e : ∀ x y, R x y ↔ S x y) : M.Rel m n S :=
  fun i j hi hj => (h i j hi hj).changePred (fun ρ => e _ _)

theorem flip (h : M.Rel m n R) : M.Rel n m (fun y x => R x y) :=
  fun i j hi hj => h j i hj hi

theorem same (m : ℕ) : M.Rel m m Eq :=
  fun _ _ hi hj => Definable.eq (hi.trans hj.symm)

theorem member (m : ℕ) : M.Rel m (m+1) M.N.mem :=
  fun _ _ hi hj => Definable.mem (by rw [hi, hj])

theorem comp (h : M.Rel m k R) (g : M.Rel k n S) :
    M.Rel m n (fun x y => ∃ z, R x z ∧ S z y) := by
  intro i j hi hj
  obtain ⟨l,hl,hu⟩ := fresh k (max i j)
  have hil : i ≠ l := by omega
  have hjl : j ≠ l := by omega
  apply (Definable.ex l ((h i l hi hl).conj (g l j hl hj))).changePred
  intro ρ
  simp only [update_same, update_ne _ _ hil, update_ne _ _ hjl]

theorem matchAll (h : M.Rel m k R) (g : M.Rel k n S) :
    M.Rel m n (fun x y => ∀ z, R x z ↔ S z y) := by
  intro i j hi hj
  obtain ⟨l,hl,hu⟩ := fresh k (max i j)
  have hil : i ≠ l := by omega
  have hjl : j ≠ l := by omega
  apply (Definable.all l ((h i l hi hl).iff (g l j hl hj))).changePred
  intro ρ
  simp only [update_same, update_ne _ _ hil, update_ne _ _ hjl]

theorem fiber (h : M.Rel m n R) (x : M.A) :
    ∃ a, ∀ y, M.N.mem y a ↔ R x y := by
  obtain ⟨i,hi,_⟩ := fresh m 0
  obtain ⟨j,hj,lt⟩ := fresh n i
  obtain ⟨a,ha⟩ := (h i j hi hj).collect (fun _ => x) j
  refine ⟨a, fun y => ?_⟩
  simpa only [update_same, update_ne _ _ lt.ne] using ha y
end Rel

/-- Boffa's maps h₀(x) = {x}, hₙ₊₁(X) = hₙ '' X, with a stratified graph. -/
structure Arrow (n : ℕ) where
  f : M.A → M.A
  inj : Function.Injective f
  graph : M.Rel n (n+1) (fun x y => f x = y)

def initial : M.Arrow 0 where
  f := M.N.singleton
  inj := by
    intro x y h
    exact (M.N.mem_singleton y x).mp
      (h ▸ (M.N.mem_singleton x x).mpr rfl)
  graph := by
    apply ((Rel.same (M := M) 0).matchAll (Rel.member 0)).congr
    intro x y
    constructor
    · intro h
      exact M.ext _ _ (fun z => (M.N.mem_singleton x z).trans
        (eq_comm.trans (h z)))
    · rintro rfl z
      exact eq_comm.trans (M.N.mem_singleton x z).symm

def Image (g : M.A → M.A) (x y : M.A) : Prop :=
  ∃ z, M.N.mem z x ∧ g z = y

theorem imageRel {n : ℕ} (g : M.Arrow n) :
    M.Rel (n+1) (n+1) (M.Image g.f) :=
  (Rel.member (M := M) n).flip.comp g.graph

noncomputable def nextArrow {n : ℕ} (g : M.Arrow n) : M.Arrow (n+1) where
  f x := Classical.choose ((M.imageRel g).fiber x)
  inj := by
    intro x y e
    apply M.ext
    intro z
    have hx := Classical.choose_spec ((M.imageRel g).fiber x) (g.f z)
    have hy := Classical.choose_spec ((M.imageRel g).fiber y) (g.f z)
    change Classical.choose ((M.imageRel g).fiber x) =
      Classical.choose ((M.imageRel g).fiber y) at e
    rw [e] at hx
    have iffImage (a : M.A) : M.Image g.f a (g.f z) ↔ M.N.mem z a := by
      constructor
      · rintro ⟨t,ht,he⟩
        exact g.inj he ▸ ht
      · exact fun h => ⟨z,h,rfl⟩
    exact (iffImage x).symm.trans (hx.symm.trans (hy.trans (iffImage y)))
  graph := by
    apply ((M.imageRel g).matchAll (Rel.member (n+1))).congr
    intro x y
    have hx := Classical.choose_spec ((M.imageRel g).fiber x)
    constructor
    · exact fun h => M.ext _ _ (fun z => (hx z).trans (h z))
    · intro h z
      change Classical.choose ((M.imageRel g).fiber x) = y at h
      subst y
      exact (hx z).symm

noncomputable def arrow : (n : ℕ) → M.Arrow n
  | 0 => M.initial
  | n+1 => M.nextArrow (arrow n)

noncomputable def up (n : ℕ) := (M.arrow n).f

theorem up_inj (n : ℕ) : Function.Injective (M.up n) := (M.arrow n).inj

theorem up_graph (n : ℕ) : M.Rel n (n+1) (fun x y => M.up n x = y) :=
  (M.arrow n).graph

theorem up_zero (x : M.A) : M.up 0 x = M.N.singleton x := rfl

theorem mem_up (n : ℕ) (x y : M.A) :
    M.N.mem y (M.up (n+1) x) ↔ ∃ z, M.N.mem z x ∧ M.up n z = y :=
  Classical.choose_spec ((M.imageRel (M.arrow n)).fiber x) y

end NF
end BoffaF
