import ZFF.Cutoffs
import ZFF.Concrete
import ZFF.SupportedFrames

/-! The two enlarged regions need only a partial colour correspondence.
Conjugating on a finite list cancels the colour change. -/
namespace ZFF.Ray
open Graph Universal

variable {U V : Nat → Nat} {R : Color → Color → Prop}
  {T : Vtx → Vtx → Prop}

def expands (h : Nat → Nat) : Nat → Nat := fun i => h i - 1

theorem inner {h : Nat → Nat} {w : Vtx} (hw : region h w) :
    region (expands h) w := Nat.le_trans (Nat.sub_le _ _) hw

theorem vertex_test (a : Nat) (u : Nat → Nat)
    (m : Universal.Match allow R T)
    (inj : ∀ {x y z}, R x z → R y z → x = y)
    (coverR : ∀ y, (∃ c, R c (color y)) → ∃ x, T x y)
    (f g : Vtx → Vtx) (hf : ∀ x, region (expands U) x → T x (f x))
    (hg : ∀ y, (∃ x, T x y) → T (g y) y) :
    VertexTest (action a u) (region U) f := by
  intro E hE
  change ∀ w ∈ E, (action a U).expanded (region U) w at hE
  rw [region_expanded] at hE
  refine ⟨E.map f,?_⟩
  intro k fix t ht
  let l := E ++ t
  have good (w : Vtx) (hw : w ∈ l) : T w (f w) :=
    hf w ((List.mem_append.mp hw).elim (hE w) (fun z => inner (ht w z)))
  let p := fun w => g (k.toFun (f w))
  have conj (w : Vtx) (hw : w ∈ l) : T (p w) (k.toFun (f w)) := by
    apply hg
    apply coverR
    rw [k.colors]
    exact ⟨_,m.colors (good w hw)⟩
  have same (w : Vtx) (hw : w ∈ l) : color (p w) = color w := by
    have h := m.colors (conj w hw)
    rw [k.colors] at h
    exact inj h (m.colors (good w hw))
  have pe (x : Vtx) (hx : x ∈ l) (y : Vtx) (hy : y ∈ l) : p x = p y → x = y := by
    intro eq
    have h := (m.one (conj x hx) (conj y hy)).mp eq
    have z := congrArg k.invFun h
    rw [k.left,k.left] at z
    exact (m.one (good x hx) (good y hy)).mpr z
  have adj (x : Vtx) (hx : x ∈ l) (y : Vtx) (hy : y ∈ l) :
      edge allow (p x) (p y) ↔ edge allow x y :=
    (m.adj (conj x hx) (conj y hy)).trans
      ((k.adj _ _).trans (m.adj (good x hx) (good y hy)).symm)
  obtain ⟨j,hj⟩ := realize l p pe same adj
  refine ⟨j,?_,?_⟩
  · intro w hw
    have hl : w ∈ l := List.mem_append.mpr (.inl hw)
    exact (hj _ hl).trans ((m.one (conj w hl) (good w hl)).mpr
      (fix _ (List.mem_map.mpr ⟨_,hw,rfl⟩)))
  · intro w hw
    have hl : w ∈ l := List.mem_append.mpr (.inr hw)
    have hup := hf (j.toFun w) (stable (expands U) j w (inner (ht w hw)))
    exact (m.one hup (conj w hl)).mp (hj _ hl)

theorem selector (L : Vtx → Vtx → Prop) :
    ∃ f : Vtx → Vtx, ∀ x, (∃ y, L x y) → L x (f x) := by
  classical
  refine ⟨fun x => if h : ∃ y, L x y then Classical.choose h else x, ?_⟩
  intro x h
  simpa only [dite_eq_left h] using Classical.choose_spec h

def frame (a : Nat) (h : Nat → Nat) : EF.Frame :=
  supportedFrame (action a h).vertex (action a h).point

def nextFrame (a : Nat) (h : Nat → Nat) : EF.Frame :=
  supportedFrame (action a h).vertex (action a h).moveSubset

theorem transport (a : Nat) (m : Universal.Match allow R T)
    (inj : ∀ {x y z}, R x z → R y z → x = y)
    (uniq : ∀ {x y z}, R x y → R x z → y = z)
    (cl : ∀ x, (∃ c, R (color x) c) → ∃ y, T x y)
    (cr : ∀ y, (∃ c, R c (color y)) → ∃ x, T x y)
    (left : ∀ x, region (expands U) x → ∃ c, R (color x) c)
    (right : ∀ y, region (expands V) y → ∃ c, R c (color y))
    (pres : ∀ x y, T x y → (region U x ↔ region V y)) :
    Nonempty (EF.Transport (frame a U) (frame a V)) := by
  obtain ⟨f,hf⟩ := selector T
  obtain ⟨g,hg⟩ := selector (fun y x => T x y)
  have l (x) (h : region (expands U) x) := hf x (cl x (left x h))
  have r (y) (h : region (expands V) y) := hg y (cr y (right y h))
  have fwd (w) (h : region U w) : region V (f w) := (pres _ _ (l w (inner h))).mp h
  have bwd (w) (h : region V w) : region U (g w) := (pres _ _ (r w (inner h))).mpr h
  have inv (w) (h : region U w) : g (f w) = w :=
    (m.one (r _ (inner (fwd w h))) (l w (inner h))).mpr rfl
  have inv' (w) (h : region V w) : f (g w) = w :=
    (m.one (l _ (inner (bwd w h))) (r w (inner h))).mp rfl
  have mr : Universal.Match allow (fun x y => R y x) (fun x y => T y x) :=
    ⟨fun p => m.colors p,fun p q => (m.one p q).symm,fun p q => (m.adj p q).symm⟩
  exact ⟨recordTransport (I a) (action a U) (region U) (region V)
    (stable U) (stable V) f g fwd bwd inv inv'
    (vertex_test a U m inj cr f g l hg)
    (vertex_test a U mr uniq cl g f r hf)⟩

theorem tail_transport (a b c d : Nat) (bc : b < c) (cd : c < d) :
    Nonempty (EF.Transport (frame a (low b c)) (frame a (highCut b c d))) := by
  have empty : Universal.Match allow (slide d) (fun _ _ => False) :=
    ⟨fun h => h.elim,fun h => h.elim,fun h => h.elim⟩
  obtain ⟨T,m,_,cl,cr⟩ := Universal.extend allow allow_symm (slide d) (slide_colors d)
    _ empty [] (fun _ _ h => h.elim)
  exact transport a m slide_inj slide_unique cl cr
    (fun x => slide_left bc cd (color x)) (fun y => slide_right bc cd (color y))
    (fun _ _ h => slide_domains bc cd (m.colors h))

end ZFF.Ray
