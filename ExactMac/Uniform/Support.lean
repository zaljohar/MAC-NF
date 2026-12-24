import ExactMac.Uniform.Lift

/-!
# Finite supports and least supports

Supports are finite in the sense of the model. The least support of a
subset is obtained by deleting vertices one at a time, along an internal
induction on finite sets.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd] [H : Twr] {Γ : Graph}
open Graph

/-- An internal action of the automorphism group. -/
class Act (Γ : Graph) (X : Type) [Int X] where
  act : Γ.Aut → X → X
  dact : Df fun p : Γ.Aut × X => act p.1 p.2
  comp : ∀ {g h k : Γ.Aut}, (∀ w, k.f w = g.f (h.f w)) → ∀ x, act k x = act g (act h x)
  one : ∀ {g : Γ.Aut}, (∀ w, g.f w = w) → ∀ x, act g x = x

@[dfn] theorem Df.act {A X : Type} [Int A] [Int X] [Act Γ X] {g : A → Γ.Aut} {f : A → X}
    (hg : Df g) (hf : Df f) : Df fun a => Act.act (g a) (f a) :=
  Df.comp2 (Act.dact (Γ := Γ) (X := X)) hg hf

namespace Act
variable {X Y : Type} [Int X] [Int Y] [Act Γ X] [Act Γ Y]

theorem inv (g : Γ.Aut) : ∃ k : Γ.Aut, (∀ w, k.f (g.f w) = w) ∧ (∀ w, g.f (k.f w) = w) ∧
    (∀ x : X, act k (act g x) = x) ∧ ∀ x : X, act g (act k x) = x := by
  obtain ⟨k, h1, h2⟩ := g.inv
  obtain ⟨u, hu⟩ := Aut.mul k g
  obtain ⟨v, hv⟩ := Aut.mul g k
  exact ⟨k, h1, h2, fun x => (comp hu x).symm.trans (one (fun w => (hu w).trans (h1 w)) x),
    fun x => (comp hv x).symm.trans (one (fun w => (hv w).trans (h2 w)) x)⟩
theorem inj (g : Γ.Aut) {x y : X} (h : act g x = act g y) : x = y := by
  obtain ⟨k, _, _, h1, _⟩ := inv (X := X) g; rw [← h1 x, h, h1]
theorem onto (g : Γ.Aut) (y : X) : ∃ x, act g x = y := by
  obtain ⟨k, _, _, _, h1⟩ := inv (X := X) g; exact ⟨_, h1 y⟩

noncomputable instance : Act Γ (X × Y) where
  act g p := (act g p.1, act g p.2)
  dact := by df
  comp h p := Prod.ext (comp h _) (comp h _)
  one h p := Prod.ext (one h _) (one h _)

/-- Fixing a set pointwise. -/
def Fix (g : Γ.Aut) (E : Pow Γ.W) : Prop := ∀ w, E w → g.f w = w
def Supp (Y : Pow X) (E : Pow Γ.W) : Prop := ∀ g : Γ.Aut, Fix g E → ∀ x, Y (act g x) ↔ Y x
def SuppPt (x : X) (E : Pow Γ.W) : Prop := ∀ g : Γ.Aut, Fix g E → act g x = x
@[dfn] theorem dfix {A : Type} [Int A] {g : A → Γ.Aut} {E : A → Pow Γ.W} (hg : Df g) (hE : Df E) :
    Dp fun a => Fix (g a) (E a) := by unfold Fix; df
@[dfn] theorem dsupp {A : Type} [Int A] {S : A → Pow X} {E : A → Pow Γ.W} (hS : Df S) (hE : Df E) :
    Dp fun a => Supp (S a) (E a) := by unfold Supp; df

theorem agree {x : X} {E : Pow Γ.W} (s : SuppPt x E) {g h : Γ.Aut} (e : ∀ w, E w → g.f w = h.f w) :
    act g x = act h x := by
  obtain ⟨k, h1, _, h3, h4⟩ := inv (X := X) h
  obtain ⟨u, hu⟩ := Aut.mul k g
  have := s u fun w hw => by rw [hu, e w hw, h1]
  rw [comp hu] at this
  rw [← h4 (act g x), this]

/-- If h preserves S and g agrees with h on a support, then g preserves S. -/
theorem transfer {S : Pow X} {E : Pow Γ.W} (s : Supp S E) {g h : Γ.Aut}
    (hh : ∀ x, S (act h x) ↔ S x) (e : ∀ w, E w → g.f w = h.f w) (x : X) : S (act g x) ↔ S x := by
  obtain ⟨l, l1, _, _, l4⟩ := inv (X := X) h
  obtain ⟨r, hr⟩ := Aut.mul l g
  have fr : Fix r E := fun w hw => by rw [hr, e w hw, l1]
  rw [← s r fr x, comp hr, ← hh (act l (act g x)), l4]
end Act

namespace Graph
/-- One vertex can be moved to another with the same colour and pattern. -/
theorem move {L : Pow Γ.W} (hL : Finite L) {v u : Γ.W} (hv : ¬ L v) (hu : ¬ L u)
    (c : Γ.col v = Γ.col u) (e : ∀ w, L w → (Γ.edge v w ↔ Γ.edge u w)) :
    ∃ g : Γ.Aut, Act.Fix g L ∧ g.f v = u := by
  have hT := (hL.map (f := fun w => (w, w)) (by df)).ins (v, u)
  have cases' : ∀ x y, (Pow.ins (v, u) (L.map (fun w => (w, w)) (by df))) (x, y) →
      (x = v ∧ y = u) ∨ (L x ∧ x = y) := by
    rintro x y (h | ⟨w, h, e⟩)
    · exact .inl (Prod.mk.inj h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e; exact .inr ⟨h, rfl⟩
  suffices ∃ g : Γ.Aut, ∀ x y, (Pow.ins (v, u) (L.map (fun w => (w, w)) (by df))) (x, y) → g.f x = y by
    obtain ⟨g, hg⟩ := this
    exact ⟨g, fun w h => hg w w (.inr ⟨w, h, rfl⟩), hg v u (.inl rfl)⟩
  refine homogeneous hT ?_ ?_ ?_
  · intro x y h
    rcases cases' x y h with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
    · exact c
    · rfl
  · intro x y z w h k
    rcases cases' x y h with ⟨rfl, rfl⟩ | ⟨a, rfl⟩ <;> rcases cases' z w k with ⟨rfl, rfl⟩ | ⟨b, rfl⟩
    · exact iff_of_true rfl rfl
    · exact iff_of_false (fun e => hv (e ▸ b)) fun e => hu (e ▸ b)
    · exact iff_of_false (fun e => hv (e ▸ a)) fun e => hu (e ▸ a)
    · exact Iff.rfl
  · intro x y z w h k
    rcases cases' x y h with ⟨rfl, rfl⟩ | ⟨a, rfl⟩ <;> rcases cases' z w k with ⟨rfl, rfl⟩ | ⟨b, rfl⟩
    · exact iff_of_false (Γ.edge_same rfl) (Γ.edge_same rfl)
    · exact e _ b
    · exact ⟨fun h => ((e _ a).mp h.symm).symm, fun h => ((e _ a).mpr h.symm).symm⟩
    · exact Iff.rfl

theorem no_edge {v w : Γ.W} (c : Γ.col v = Γ.col w) : ¬ Γ.edge v w := fun h =>
  Fit.irrefl c (Γ.edge_fit h)
end Graph

namespace Act
variable {X Y : Type} [Int X] [Int Y] [Act Γ X] [Act Γ Y]

theorem outside {g : Γ.Aut} {E : Pow Γ.W} {v : Γ.W} (fg : Fix g (E.del v)) (ne : g.f v ≠ v) :
    ¬ E (g.f v) := fun h => ne (g.inj (fg _ ⟨h, ne⟩))
theorem profile {g : Γ.Aut} {E : Pow Γ.W} {v : Γ.W} (fg : Fix g (E.del v)) (w : Γ.W) (h : E w) :
    Γ.edge (g.f v) w ↔ Γ.edge v w := by
  by_cases e : w = v
  · subst e; exact iff_of_false (no_edge (g.col _)) (no_edge rfl)
  · have := g.edge v w; rwa [fg w ⟨h, e⟩] at this

/-- A vertex missing from another support can be deleted. -/
theorem delete {S : Pow X} {E D : Pow Γ.W} (fE : Finite E) (fD : Finite D) {v : Γ.W}
    (sE : Supp S E) (sD : Supp S D) (hd : ¬ D v) : Supp S (E.del v) := by
  intro g fg
  by_cases eq : g.f v = v
  · exact sE g fun w hw => by
      by_cases h : w = v
      · rw [h, eq]
      · exact fg w ⟨hw, h⟩
  have fF : Finite (E.del v) := fE.sub fun _ h => h.1
  have fL := fF.un fD
  have hv : ¬ (E.del v).un D v := fun h => h.elim (fun h => h.2 rfl) hd
  obtain ⟨u, cu, _, hu, eu⟩ := Γ.fresh (fL.ins v) (Γ.col_ok v) ⟨fun w => Γ.edge v w, by df⟩ zero
  have uv : u ≠ v := fun h => hu (.inl h)
  have huL : ¬ (E.del v).un D u := fun h => hu (.inr h)
  have pat : ∀ w, (E.del v).un D w → (Γ.edge v w ↔ Γ.edge u w) := fun w h =>
    ⟨fun e => (eu w (.inr h)).mpr ⟨Γ.edge_fit e, e⟩, fun e => ((eu w (.inr h)).mp e).2⟩
  obtain ⟨h, fh, ah⟩ := Graph.move fL hv huL cu.symm pat
  have fhE : Fix h (E.del v) := fun w hw => fh w (.inl hw)
  have moved : h.f v ≠ v := by rw [ah]; exact uv
  obtain ⟨k, fk, ak⟩ := Graph.move fE (outside fhE moved) (outside fg eq)
    ((h.col v).trans (g.col v).symm) fun w hw => (profile fhE w hw).trans (profile fg w hw).symm
  obtain ⟨m, hm⟩ := Aut.mul k h
  refine transfer sE (h := m) (fun x => ?_) fun w hw => ?_
  · rw [comp hm, sE k fk, sD h fun w hw => fh w (.inr hw)]
  · rw [hm]
    by_cases e : w = v
    · rw [e, ak]
    · rw [fg w ⟨hw, e⟩, fhE w ⟨hw, e⟩, fk w hw]

/-- Every point has a finite support inside V. -/
def Cover (X : Type) [Int X] [Act Γ X] (V : Pow Γ.W) : Prop :=
  ∀ x : X, ∃ L, Finite L ∧ (∀ w, L w → V w) ∧ SuppPt x L
theorem Cover.prod {V : Pow Γ.W} (h : Cover X V) (k : Cover Y V) : Cover (X × Y) V := by
  intro p
  obtain ⟨L, a, b, c⟩ := h p.1; obtain ⟨M, a', b', c'⟩ := k p.2
  exact ⟨L.un M, a.un a', fun w h => h.elim (b w) (b' w), fun g h =>
    Prod.ext (c g fun w l => h w (.inl l)) (c' g fun w l => h w (.inr l))⟩
def Closed (V : Pow Γ.W) : Prop := ∀ (g : Γ.Aut) w, V w → V (g.f w)
def Near (V : Pow Γ.W) (v : Γ.W) : Prop := V v ∨ ∃ w, V w ∧ Γ.edge v w

/-- A vertex away from the visible region can be deleted. -/
theorem delete_far {S : Pow X} {E V : Pow Γ.W} (fE : Finite E) {v : Γ.W} (sE : Supp S E)
    (cover : Cover X V) (cl : Closed V) (far : ¬ Near V v) : Supp S (E.del v) := by
  intro g fg x
  obtain ⟨M, fM, MV, sx⟩ := cover x
  have fF : Finite (E.del v) := fE.sub fun _ h => h.1
  have fL := fF.un (fM.map (f := g.f) (by df))
  have vv : ¬ V v := fun h => far (.inl h)
  have remote : ∀ w, V w → ¬ Γ.edge v w := fun w h e => far (.inr ⟨w, h, e⟩)
  have av : ¬ (E.del v).un (M.map g.f (by df)) v := by
    rintro (h | ⟨w, h, e⟩)
    · exact h.2 rfl
    · exact vv (e ▸ cl g w (MV w h))
  have av' : ¬ (E.del v).un (M.map g.f (by df)) (g.f v) := by
    rintro (h | ⟨w, h, e⟩)
    · exact h.2 (g.inj (fg _ h))
    · exact vv (g.inj e ▸ MV w h)
  obtain ⟨k, fk, ak⟩ := Graph.move fL av' av (g.col v) (by
    rintro w (h | ⟨r, h, rfl⟩)
    · exact profile fg w h.1
    · exact iff_of_false (fun e => remote r (MV r h) ((g.edge v r).mp e))
        (remote _ (cl g r (MV r h))))
  obtain ⟨m, hm⟩ := Aut.mul k g
  have fm : Fix m E := fun w hw => by
    rw [hm]
    by_cases e : w = v
    · rw [e, ak]
    · rw [fg w ⟨hw, e⟩]; exact fk w (.inl ⟨hw, e⟩)
  rw [agree sx (h := m) fun w hw => by rw [hm]; exact (fk _ (.inr ⟨w, hw, rfl⟩)).symm]
  exact sE m fm x

/-- The least finite support, defined as an intersection. -/
def lsup (Γ : Graph) {X : Type} [Int X] [Act Γ X] (S : Pow X) : Pow Γ.W :=
  ⟨fun v => ∀ D : Pow Γ.W, Finite D → Supp S D → D v, by df⟩
@[dfn] theorem dlsup {A : Type} [Int A] {S : A → Pow X} (hS : Df S) :
    Df fun a => lsup Γ (S a) := by unfold lsup; df

/-- Deleting finitely many removable vertices. -/
theorem delete_many {S : Pow X} {E t : Pow Γ.W} (ft : Finite t) (sE : Supp S E) (fE : Finite E)
    (h : ∀ v, t v → ∀ E, Finite E → Supp S E → Supp S (E.del v)) :
    Supp S ⟨fun w => E w ∧ ¬ t w, by df⟩ := by
  refine ft.ind (P := fun t => (∀ v, t v → ∀ E, Finite E → Supp S E → Supp S (E.del v)) →
    Supp S ⟨fun w => E w ∧ ¬ t w, by df⟩) (by df) ?_ ?_ h
  · intro _
    rwa [show (⟨fun w => E w ∧ ¬ (Pow.em : Pow Γ.W) w, by df⟩ : Pow Γ.W) = E from
      Pow.ext fun w => and_iff_left id]
  · intro t v _ ih h
    have := h v (.inl rfl) _ (fE.sub fun w (h : E w ∧ ¬ t w) => h.1) (ih fun v hv => h v (.inr hv))
    refine cast (congrArg (Supp S) ?_) this
    refine Pow.ext fun w => ?_
    constructor
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun h => h.elim c b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, fun h => b (.inr h)⟩, fun h => b (.inl h)⟩

theorem lsup_spec {S : Pow X} {E : Pow Γ.W} (fE : Finite E) (sE : Supp S E) :
    Finite (lsup Γ S) ∧ Supp S (lsup Γ S) := by
  have fl : Finite (lsup Γ S) := fE.sub fun v h => h E fE sE
  refine ⟨fl, ?_⟩
  have ft : Finite (⟨fun w => E w ∧ ¬ lsup Γ S w, by df⟩ : Pow Γ.W) := fE.sub fun _ h => h.1
  have := delete_many ft sE fE fun v hv E' fE' sE' => by
    obtain ⟨D, hD⟩ := not_forall.mp hv.2
    obtain ⟨fD, hD⟩ := Classical.not_imp.mp hD
    obtain ⟨sD, hD⟩ := Classical.not_imp.mp hD
    exact delete fE' fD sE' sD hD
  refine cast (congrArg (Supp S) ?_) this
  exact Pow.ext fun w => ⟨fun h => by_contra fun k => h.2 ⟨h.1, k⟩, fun h => ⟨h E fE sE, fun k => k.2 h⟩⟩

theorem lsup_near {S : Pow X} {E V : Pow Γ.W} (fE : Finite E) (sE : Supp S E) (cover : Cover X V)
    (cl : Closed V) (v : Γ.W) (hv : lsup Γ S v) : Near V v := by
  by_contra far
  obtain ⟨fl, sl⟩ := lsup_spec fE sE
  exact (hv ((lsup Γ S).del v) (fl.sub fun _ h => h.1) (delete_far fl sl cover cl far)).2 rfl

/-! ## The supported power set -/

def push (g : Γ.Aut) (S : Pow X) : Pow X := ⟨fun y => ∃ x, S x ∧ act g x = y, by df⟩
@[dfn] theorem dpush {A : Type} [Int A] {g : A → Γ.Aut} {S : A → Pow X} (hg : Df g) (hS : Df S) :
    Df fun a => push (g a) (S a) := by unfold push; df
theorem push_iff (g : Γ.Aut) (S : Pow X) (x : X) : push g S (act g x) ↔ S x :=
  ⟨fun ⟨_, h, e⟩ => inj g e ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem push_supp {S : Pow X} {E : Pow Γ.W} (s : Supp S E) (g : Γ.Aut) :
    Supp (push g S) (E.map g.f (by df)) := by
  intro k fk y
  obtain ⟨x, rfl⟩ := onto g y
  obtain ⟨l, l1, l2, l3, l4⟩ := inv (X := X) g
  obtain ⟨a, ha⟩ := Aut.mul k g
  obtain ⟨b, hb⟩ := Aut.mul l a
  have fb : Fix b E := fun w hw => by rw [hb, ha, fk _ ⟨w, hw, rfl⟩, l1]
  rw [push_iff, ← s b fb x, ← push_iff g S (act b x), comp hb, l4, comp ha]
theorem lsup_push {S : Pow X} (g : Γ.Aut) (w : Γ.W) : lsup Γ (push g S) (g.f w) ↔ lsup Γ S w := by
  obtain ⟨l, l1, l2, l3, l4⟩ := inv (X := X) g
  have back : push l (push g S) = S := Pow.ext fun x => by
    rw [← push_iff g S x, ← push_iff l (push g S), l3]
  constructor
  · intro h D fD sD
    obtain ⟨v, hv, e⟩ := h _ (fD.map (f := g.f) (by df)) (push_supp sD g)
    exact g.inj e ▸ hv
  · intro h D fD sD
    have := push_supp sD l
    rw [back] at this
    obtain ⟨v, hv, e⟩ := h _ (fD.map (f := l.f) (by df)) this
    rw [← e, l2]; exact hv

theorem dSup : Dp fun S : Pow X => ∃ E : Pow Γ.W, Finite E ∧ Supp S E := by df
end Act

/-- All finitely supported subsets. -/
def Sup (Γ : Graph) (X : Type) [Int X] [Act Γ X] : Type :=
  {S : Pow X // ∃ E : Pow Γ.W, Finite E ∧ Act.Supp S E}

namespace Sup
variable {X : Type} [Int X] [Act Γ X]
noncomputable instance : Int (Sup Γ X) := Int.sub Act.dSup
theorem dval {A : Type} [Int A] {f : A → Sup Γ X} (h : Df f) : Df fun a => (f a).1 :=
  Df.val (h := Act.dSup) h
theorem dinto {A : Type} [Int A] {f : A → Sup Γ X} (h : Df fun a => (f a).1) : Df f :=
  Df.into (h := Act.dSup) h

noncomputable instance : Act Γ (Sup Γ X) where
  act g S := ⟨Act.push g S.1, S.2.elim fun E h => ⟨_, h.1.map (f := g.f) (by df), Act.push_supp h.2 g⟩⟩
  dact := dinto (Act.dpush Df.id'.fst (dval Df.id'.snd))
  comp h S := Subtype.ext (Pow.ext fun x => by
    constructor
    · rintro ⟨y, a, rfl⟩; exact ⟨_, ⟨y, a, rfl⟩, (Act.comp h y).symm⟩
    · rintro ⟨_, ⟨y, a, rfl⟩, rfl⟩; exact ⟨y, a, Act.comp h y⟩)
  one h S := Subtype.ext (Pow.ext fun x =>
    ⟨fun ⟨y, a, e⟩ => by rw [Act.one h] at e; exact e ▸ a, fun a => ⟨x, a, Act.one h x⟩⟩)
theorem act_iff (g : Γ.Aut) (S : Sup Γ X) (x : X) : (Act.act g S).1 (Act.act g x) ↔ S.1 x :=
  Act.push_iff g S.1 x
end Sup
end ExactMac.Internal.Uniform
