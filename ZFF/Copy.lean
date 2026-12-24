import ZFF.Symmetry
import ZFF.Fibre
import ZFF.BitSystem
import ZFF.Check

/-!
# Distinct names for the points of a permutation set

A labelled row names those columns where the chosen bit is one. A point
names the set of *all* rows in its fibre. Individual rows retain their
labels, but the collection is independent of the fibre permutation.
-/
namespace ZFF.Force
namespace Copy

variable {X L : Type}

variable (c : K L → Name (Condition X L)) (l : L)

noncomputable def row (x : Label X L) : Name (Condition X L) :=
  .node (K L) (fun k => oneBit l (x.1,x.2,k) true) c

noncomputable def point (x : X) : Name (Condition X L) :=
  .node (K L) (fun _ => Site.top) (fun i => row c l (x,i))

variable (hc : ∀ s : Iso (Condition X L), ∀ k, Name.map s.f (c k) = c k)
variable (sep : ∀ i j p, Name.eqv (c i) (c j) p → i = j)

include hc in
theorem map_row (τ : Perm X) (σ : X → Perm (K L)) (x : Label X L) :
    Name.map (isoBits τ σ).f (row c l x) = row c l ((labelPerm τ σ).f x) := by
  unfold row
  rw [Name.map]
  have eq : (fun k => (isoBits τ σ).f (oneBit l (x.1,x.2,k) true)) =
      (fun k => oneBit l (τ.f x.1, (σ x.1).f x.2, k) true) :=
    funext (fun k => isoBits_oneBit τ σ l (x.1,x.2,k) true)
  rw [eq, funext (hc (isoBits τ σ))]
  rfl

include hc in
theorem map_point (τ : Perm X) (σ : X → Perm (K L)) (x : X)
    (p : Condition X L) :
    Name.eqv (Name.map (isoBits τ σ).f (point c l x)) (point c l (τ.f x)) p := by
  rw [point,Name.map]
  apply Name.eqv_iff.mpr
  constructor
  · intro i q _ _
    change K L at i
    change Name.mem (Name.map _ (row c l (x,i))) _ q
    rw [map_row c l hc]
    exact Name.kid_mem (point c l (τ.f x)) ((σ x).f i) (Site.le_top q)
  · intro i q _ _
    change K L at i
    apply Name.mem_iff.mpr
    intro r _
    refine ⟨r, Site.refl r, (σ x).g i, ?_, ?_⟩
    · change r ≤ (isoBits τ σ).f Site.top
      rw [(isoBits τ σ).top]
      exact Site.le_top _
    · change Name.eqv (row c l (τ.f x,i))
        (Name.map _ (row c l (x,(σ x).g i))) r
      rw [map_row c l hc]
      change Name.eqv _ (row c l (τ.f x,(σ x).f ((σ x).g i))) r
      rw [(σ x).right]
      exact Name.refl _ _

include sep in
theorem row_ne (x y : Label X L) (p : Condition X L) (h : Name.eqv (row c l x) (row c l y) p)
    (k : K L) (yes : p.val (x.1,x.2,k) = some true)
    (no : p.val (y.1,y.2,k) = some false) : False := by
  have hit := (Name.eqv_iff.mp h).1 k p (Site.refl p)
    ((oneBit_le l (x.1,x.2,k) true p).mpr yes)
  obtain ⟨r, rp, j, pos, eq⟩ := Name.mem_iff.mp hit p (Site.refl p)
  change K L at j
  change r ≤ oneBit l (y.1, y.2, j) true at pos
  have eqj := sep k j r eq
  subst j
  have ht := (oneBit_le l _ true r).mp pos
  have hf := rp _ false no
  exact Bool.noConfusion (Option.some.inj (ht.symm.trans hf))

include sep in
theorem row_inj (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (x y : Label X L) (p : Condition X L)
    (h : Name.eqv (row c l x) (row c l y) p) : x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨q,qp,k,yes,no⟩ := distinguish pair inj nat ni p x y ne
  exact row_ne c l sep x y q ((Name.eqv _ _).mono qp h) k yes no

include sep in
theorem point_inj (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (x y : X) (p : Condition X L)
    (h : Name.eqv (point c l x) (point c l y) p) : x = y := by
  let empty : K L := fun _ => False
  have hit := (Name.eqv_iff.mp h).1 empty p (Site.refl p) (Site.le_top p)
  obtain ⟨r,_,j,_,eq⟩ := Name.mem_iff.mp hit p (Site.refl p)
  exact congrArg Prod.fst (row_inj c l sep pair inj nat ni (x,empty) (y,j) r eq)

end Copy
end ZFF.Force

namespace ZFF.Force.System
variable {X L : Type}

/-- Individual rows need their label as a support, but the whole fibre
only needs the support of its original point. -/
theorem copiesOfLabels (S : System (Condition X L))
    (τ : S.G → Perm X) (σ : S.G → X → Perm (K L))
    (shift : ∀ g, S.shift g = isoBits (τ g) (σ g))
    (hLabel : ∀ a, S.often (fun g => (labelPerm (τ g) (σ g)).f a = a))
    (hPoint : ∀ x, S.often (fun g => (τ g).f x = x))
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (c : K L → Name (Condition X L))
    (hc : ∀ s : Iso (Condition X L), ∀ k, Name.map s.f (c k) = c k)
    (sep : ∀ i j p, Name.eqv (c i) (c j) p → i = j)
    (ok : ∀ k, S.good (c k)) :
    ∃ f : X → S.HS, (∀ x y p, S.bv.eqv (f x) (f y) p → x = y) ∧
      ∀ g x p, S.bv.eqv (S.move g (f x)) (f ((τ g).f x)) p := by
  let l := nat 0
  have hr (z : Label X L) : S.good (Copy.row c l z) := by
    apply (S.good_iff _).mpr
    refine ⟨S.upward (hLabel z) ?_, fun k => ok k⟩
    intro g hg p
    rw [shift g, Copy.map_row c l hc, hg]
    exact Name.refl _ _
  have hp (x : X) : S.good (Copy.point c l x) := by
    apply (S.good_iff _).mpr
    refine ⟨S.upward (hPoint x) ?_, fun k => hr (x,k)⟩
    intro g hg p
    rw [shift g]
    have h := Copy.map_point c l hc (τ g) (σ g) x p
    rw [hg] at h
    exact h
  refine ⟨fun x => ⟨_,hp x⟩, Copy.point_inj c l sep pair inj nat ni, ?_⟩
  intro g x p
  change Name.eqv (Name.map (S.shift g).f (Copy.point c l x)) (Copy.point c l ((τ g).f x)) p
  rw [shift g]
  exact Copy.map_point c l hc (τ g) (σ g) x p

end ZFF.Force.System

namespace ZFF.Force

theorem copiedPoints (a : Nat) (h : Nat → Nat) (L : Type)
    (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat) :
    ∃ f : Ray.X a h → (bits a h L).HS,
      (∀ x y p, (bits a h L).bv.eqv (f x) (f y) p → x = y) ∧
      ∀ (g : Lift a h L) x p, (bits a h L).bv.eqv ((bits a h L).move g (f x))
        (f ((Ray.action a h).point g.base x)) p := by
  obtain ⟨c,hc,sep,ok⟩ := checkLabels (bits a h L) (K L)
  refine (bits a h L).copiesOfLabels (fun g : Lift a h L => actionPerm a h g.base)
    (fun g : Lift a h L => g.rows) (fun _ => rfl) ?_ ?_ pair inj nat ni c hc sep ok
  · intro d
    exact ⟨[], [d], fun _ _ hh => hh d (List.mem_singleton.mpr rfl)⟩
  · intro x
    obtain ⟨E, hE, _⟩ := Ray.cover a h x
    exact ⟨E, [], fun g hs _ => hE g.base hs⟩

end ZFF.Force
