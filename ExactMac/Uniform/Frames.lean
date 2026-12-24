import ExactMac.Uniform.Record
import ExactMac.GraphLimit

/-!
# Supported relations and the closure conditions

For any internal action with finite supports of points, the supported
subsets and symmetric relations have the closure properties required by the
graph comparison criterion. An equivariant bijection transports all of them.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd] [H : Twr] {Γ : Graph}
open Graph Act ZFF.EF

/-- An internal symmetric relation with finite support. -/
def SG (Γ : Graph) {X : Type} [Int X] [Act Γ X] (R : X → X → Prop) : Prop :=
  (∀ x y, R x y ↔ R y x) ∧ (Dp fun p : X × X => R p.1 p.2) ∧
    ∃ E : Pow Γ.W, Finite E ∧ ∀ g : Γ.Aut, Fix g E → ∀ x y, R (act g x) (act g y) ↔ R x y

def sframe (Γ : Graph) (X : Type) [Int X] [Act Γ X] : Frame.{0,0} :=
  ⟨X, {R : X → X → Prop // SG Γ R}, fun R => R.1⟩

section
variable {X Y : Type} [Int X] [Int Y] [Act Γ X] [Act Γ Y]

theorem sg_diag {P : X → Prop} (d : Dp P)
    (h : ∃ E : Pow Γ.W, Finite E ∧ ∀ g : Γ.Aut, Fix g E → ∀ x, P (act g x) ↔ P x) :
    SG Γ fun x y => x = y ∧ P x := by
  refine ⟨fun x y => ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩, by df, ?_⟩
  obtain ⟨E, f, h⟩ := h
  exact ⟨E, f, fun g hg x y => and_congr ⟨Act.inj g, congrArg _⟩ (h g hg x)⟩

/-- An isomorphism of the two frames of supported relations, given by a map
belonging to the model. -/
def DT (Γ : Graph) (X Y : Type) [Int X] [Int Y] [Act Γ X] [Act Γ Y] : Prop :=
  ∃ t : Transport (sframe Γ X) (sframe Γ Y), Df (A := X) (B := Y) t.f

/-- Transport along an equivariant bijection. -/
theorem equi {f : X → Y} (df' : Df f) (inj : ∀ {a b}, f a = f b → a = b) (onto' : ∀ b, ∃ a, f a = b)
    (e : ∀ (g : Γ.Aut) a, f (act g a) = act g (f a)) :
    DT Γ X Y := by
  refine ⟨{
    f := f, inject := fun _ _ => inj, onto := onto', forward := ?_, backward := ?_ }, df'⟩
  · rintro ⟨R, h1, h2, E, fE, h3⟩
    have key : ∀ x y, (∃ a b, f a = f x ∧ f b = f y ∧ R a b) ↔ R x y := fun x y =>
      ⟨fun ⟨a, b, h, k, r⟩ => inj h ▸ inj k ▸ r, fun r => ⟨x, y, rfl, rfl, r⟩⟩
    refine ⟨⟨fun u v => ∃ a b, f a = u ∧ f b = v ∧ R a b, ?_, by df, E, fE, ?_⟩, fun x y =>
      (key x y).symm⟩
    · exact fun u v => ⟨fun ⟨a, b, h, k, r⟩ => ⟨b, a, k, h, (h1 a b).mp r⟩,
        fun ⟨a, b, h, k, r⟩ => ⟨b, a, k, h, (h1 a b).mp r⟩⟩
    · intro g hg u v
      obtain ⟨x, rfl⟩ := onto' u; obtain ⟨y, rfl⟩ := onto' v
      beta_reduce; rw [← e, ← e, key, key]; exact h3 g hg x y
  · rintro ⟨R, h1, h2, E, fE, h3⟩
    exact ⟨⟨fun a b => R (f a) (f b), fun a b => h1 _ _, by df, E, fE, fun g hg x y => by
      beta_reduce; rw [e, e]; exact h3 g hg _ _⟩, fun x y => Iff.rfl⟩

/-! ## The five closure conditions -/

def IsS (Γ : Graph) {X : Type} [Int X] [Act Γ X] (Y : X → Prop) : Prop :=
  Dp Y ∧ ∃ E : Pow Γ.W, Finite E ∧ ∀ g : Γ.Aut, Fix g E → ∀ x, Y (act g x) ↔ Y x
def toS (b : {b : X → Prop // IsS Γ b}) : Sup Γ X := ⟨⟨b.1, b.2.1⟩, b.2.2⟩
def ofS (s : Sup Γ X) : {b : X → Prop // IsS Γ b} := ⟨s.1.has, s.1.ok, s.2⟩

def IP (b : Pow X) (x y : X) : Prop := ∀ t, b t ↔ t = x ∨ t = y
@[dfn] theorem dIP {A : Type} [Int A] {b : A → Pow X} {x y : A → X} (h : Df b) (h1 : Df x)
    (h2 : Df y) : Dp fun a => IP (b a) (x a) (y a) := by unfold IP; df
theorem IP_act (g : Γ.Aut) (b : Sup Γ X) (x y : X) :
    IP (act g b).1 (act g x) (act g y) ↔ IP b.1 x y := by
  constructor
  · intro h t
    exact (Sup.act_iff g b t).symm.trans ((h (act g t)).trans
      (or_congr ⟨Act.inj g, congrArg _⟩ ⟨Act.inj g, congrArg _⟩))
  · intro h t
    obtain ⟨t, rfl⟩ := onto g t
    exact (Sup.act_iff g b t).trans ((h t).trans
      (or_congr ⟨congrArg _, Act.inj g⟩ ⟨congrArg _, Act.inj g⟩))

theorem exA (g : Γ.Aut) {P : X → Prop} : (∃ x, P x) ↔ ∃ x, P (act g x) :=
  ⟨fun ⟨x, h⟩ => by obtain ⟨x, rfl⟩ := onto g x; exact ⟨x, h⟩, fun ⟨x, h⟩ => ⟨_, h⟩⟩

theorem fix_un {g : Γ.Aut} {D E : Pow Γ.W} (h : Fix g (D.un E)) : Fix g D ∧ Fix g E :=
  ⟨fun w k => h w (.inl k), fun w k => h w (.inr k)⟩

def sorted (V : Pow Γ.W) (cov : Cover X V) : GraphLimit.Sorted where
  X := X
  B := IsS Γ
  R := SG Γ
  Q q := ∃ Q : Sup Γ X → Sup Γ X → Prop, SG Γ Q ∧ ∀ b c, q b c ↔ Q (toS b) (toS c)
  stroke := by
    rintro a ⟨d, D, fD, hD⟩ b ⟨e, E, fE, hE⟩
    exact ⟨by df, D.un E, fD.un fE, fun g hg x =>
      not_congr (and_congr (hD g (fix_un hg).1 x) (hE g (fix_un hg).2 x))⟩
  single := by
    intro x
    obtain ⟨L, fL, _, hL⟩ := cov x
    refine ⟨by df, L, fL, fun g hg y => ⟨fun h => Act.inj g (h.trans (hL g hg).symm), ?_⟩⟩
    rintro rfl; exact hL g hg
  loops := by
    rintro r ⟨_, d, E, fE, h⟩
    exact ⟨by df, E, fE, fun g hg x => h g hg x x⟩
  diagonal := by
    rintro b ⟨d, h⟩
    exact ⟨_, sg_diag d h, fun x => and_iff_right rfl⟩
  union := by
    rintro q ⟨Q, ⟨_, d, E, fE, h⟩, hq⟩
    have dv : Df fun s : Sup Γ X => s.1 := Sup.dval Df.id'
    have : ∀ x, (∃ c, q c c ∧ c.1 x) ↔ ∃ c : Sup Γ X, Q c c ∧ c.1 x := fun x =>
      ⟨fun ⟨c, h1, h2⟩ => ⟨toS c, (hq c c).mp h1, h2⟩, fun ⟨c, h1, h2⟩ => ⟨ofS c, (hq _ _).mpr h1, h2⟩⟩
    refine ⟨Dp.congr (P := fun x => ∃ c : Sup Γ X, Q c c ∧ c.1 x) (by df) this, E, fE, fun g hg x => ?_⟩
    beta_reduce; rw [this, this, exA g]
    exact exists_congr fun c => and_congr (h g hg c c) (Sup.act_iff g c x)
  comp := by
    rintro q ⟨Q, ⟨_, d, D, fD, hD⟩, hq⟩ q' ⟨Q', ⟨_, d', E, fE, hE⟩, hq'⟩
    have dv : Df fun s : Sup Γ X => s.1 := Sup.dval Df.id'
    let P : Sup Γ X → Prop := fun c => ∃ x y z, ∃ d e : Sup Γ X,
      IP d.1 x y ∧ IP e.1 y z ∧ IP c.1 x z ∧ Q d d ∧ Q' e e
    have hP : SG Γ fun x y : Sup Γ X => x = y ∧ P x := by
      refine sg_diag (by dsimp only [P]; df) ⟨D.un E, fD.un fE, fun g hg c => ?_⟩
      dsimp only [P]
      rw [exA g]; refine exists_congr fun x => ?_
      rw [exA g]; refine exists_congr fun y => ?_
      rw [exA g]; refine exists_congr fun z => ?_
      rw [exA g]; refine exists_congr fun d => ?_
      rw [exA g]; refine exists_congr fun e => ?_
      exact and_congr (IP_act g d x y) (and_congr (IP_act g e y z) (and_congr (IP_act g c x z)
        (and_congr (hD g (fix_un hg).1 d d) (hE g (fix_un hg).2 e e))))
    refine ⟨fun b c => toS b = toS c ∧ P (toS b), ⟨_, hP, fun _ _ => Iff.rfl⟩, fun c =>
      (and_iff_right rfl).trans ?_⟩
    constructor
    · rintro ⟨x, y, z, d, e, h1, h2, h3, h4, h5⟩
      exact ⟨x, y, z, ofS d, ofS e, h1, h2, h3, (hq _ _).mpr h4, (hq' _ _).mpr h5⟩
    · rintro ⟨x, y, z, d, e, h1, h2, h3, h4, h5⟩
      exact ⟨x, y, z, toS d, toS e, h1, h2, h3, (hq _ _).mp h4, (hq' _ _).mp h5⟩
  overlap := by
    have dv : Df fun s : Sup Γ X => s.1 := Sup.dval Df.id'
    refine ⟨_, ⟨fun b c => ∃ x, b.1 x ∧ c.1 x, ⟨fun b c => exists_congr fun x => and_comm, by df,
      .em, .em, fun g _ b c => ?_⟩, fun _ _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩
    beta_reduce; rw [exA g]
    exact exists_congr fun x => and_congr (Sup.act_iff g b x) (Sup.act_iff g c x)
  hat := by
    rintro r ⟨_, d, E, fE, h⟩
    have dv : Df fun s : Sup Γ X => s.1 := Sup.dval Df.id'
    let P : Sup Γ X → Prop := fun b => ∃ x y, IP b.1 x y ∧ r x y
    have hP : SG Γ fun x y : Sup Γ X => x = y ∧ P x := by
      refine sg_diag (by dsimp only [P]; df) ⟨E, fE, fun g hg c => ?_⟩
      dsimp only [P]
      rw [exA g]; refine exists_congr fun x => ?_
      rw [exA g]; refine exists_congr fun y => ?_
      exact and_congr (IP_act g c x y) (h g hg x y)
    exact ⟨fun b c => toS b = toS c ∧ P (toS b), ⟨_, hP, fun _ _ => Iff.rfl⟩, fun c =>
      (and_iff_right rfl)⟩

theorem sorted_points (V : Pow Γ.W) (cov : Cover X V) : (sorted V cov).points = sframe Γ X := rfl

theorem sorted_sets (V : Pow Γ.W) (cov : Cover X V) :
    Nonempty (Transport (sorted V cov).sets (sframe Γ (Sup Γ X))) := by
  refine ⟨{
    f := fun b : {b : X → Prop // IsS Γ b} => toS b
    inject := fun a b h => Subtype.ext (congrArg (fun s : Sup Γ X => s.1.has) h)
    onto := fun s => ⟨(ofS (X := X) s : {b : X → Prop // IsS Γ b}), rfl⟩
    forward := ?_, backward := ?_ }⟩
  · rintro ⟨q, Q, hQ, h⟩; exact ⟨⟨Q, hQ⟩, h⟩
  · rintro ⟨Q, hQ⟩
    exact ⟨⟨fun b c : {b : X → Prop // IsS Γ b} => Q (toS b) (toS c), Q, hQ, fun _ _ => Iff.rfl⟩,
      fun _ _ => Iff.rfl⟩
end
end ExactMac.Internal.Uniform
