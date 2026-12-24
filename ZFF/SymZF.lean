import ZFF.Equivariance
import ZFF.RealizeName
import ZFF.Foundation

/-!
# Boolean truth of the pure ZF axioms in hereditarily symmetric names

Separation filters children of a name. Power Set uses the small type of
membership tables on those children times the set of conditions.
Replacement selects representatives indexed by children and conditions.
Its predicate only collects outputs that are unique for their input,
so the same construction works globally and agrees with the full image
on any condition forcing functionality.
-/

namespace ZFF.Force.System
variable {P : Type} [Site P] (S : System P)

theorem separate (a : S.HS) (φ : S.HS → Truth P)
    (hp : S.bv.Pure 1 (fun ρ => φ ρ.1)) :
    (Truth.ex fun b => Truth.all fun x =>
      (S.bv.mem x b).iff ((S.bv.mem x a).and (φ x))) Site.top := by
  let f (x : S.HS) := (S.bv.mem x a).and (φ x)
  have hf : S.bv.Pure 1 (fun ρ => f ρ.1) :=
    .and (.mem .v0 (.param a)) hp
  obtain ⟨b,hb⟩ := S.realize f
    (fun _ _ _ e => (S.bv.congr_one (φ := f) hf e).mp)
    (S.pure_one (φ := f) hf) (S.kid a)
    (S.bounds_kids a (φ := f) (fun _ _ h => h.1))
  exact S.intro_set (φ := f) b hb

/-- Every internal subset, even one forced to be a subset only locally,
is represented at that very condition by a table on the original children. -/
theorem subset_code (a x : S.HS) (p : P) (h : S.bv.sub x a p) :
    ∃ f : S.Codes (S.kid a), S.bv.eqv x (S.decode (S.kid a) f) p := by
  let φ (u : S.HS) := (S.bv.mem u a).and (S.bv.mem u x)
  have hp : S.bv.Pure 1 (fun ρ => φ ρ.1) :=
    .and (.mem .v0 (.param a)) (.mem .v0 (.param x))
  obtain ⟨f,hf⟩ := S.realize_code φ
    (fun _ _ _ e => (S.bv.congr_one (φ := φ) hp e).mp)
    (S.pure_one (φ := φ) hp) (S.kid a)
    (S.bounds_kids a (φ := φ) (fun _ _ t => t.1))
  refine ⟨f, S.extensionality _ _ p (Site.le_top p) ?_⟩
  intro y
  exact ⟨fun q hq t => (hf q y).mpr ⟨h y q hq t,t⟩,
    fun q _ t => ((hf q y).mp t).2⟩

theorem power (a : S.HS) :
    (Truth.ex fun b => Truth.all fun y => (S.bv.mem y b).iff (S.bv.sub y a)) Site.top := by
  let φ (x : S.HS) := S.bv.sub x a
  have hp : S.bv.Pure 1 (fun ρ => φ ρ.1) :=
    .all (.imp (.mem .v0 .v1) (.mem .v0 (.param a)))
  have bound : S.Bounds φ (S.decode (S.kid a)) := by
    intro p x h q hq
    exact ⟨q, Site.refl q, S.subset_code a x q ((φ x).mono hq h)⟩
  obtain ⟨b, hb⟩ := S.realize φ
    (fun _ _ _ e => (S.bv.congr_one (φ := φ) hp e).mp)
    (S.pure_one (φ := φ) hp) _ bound
  exact S.intro_set (φ := φ) b hb

/-- At a given input x the selected output y must be unique. -/
def uniqueAt (φ : S.HS → S.HS → Truth P) (x y : S.HS) : Truth P :=
  (φ x y).and (Truth.all fun z => (φ x z).imp (S.bv.eqv z y))

def uniqueImage (a : S.HS) (φ : S.HS → S.HS → Truth P) (y : S.HS) : Truth P :=
  Truth.ex fun x => (S.bv.mem x a).and (S.uniqueAt φ x y)

variable (a : S.HS) (φ : S.HS → S.HS → Truth P)
variable (hp : S.bv.Pure 2 (fun ρ => φ ρ.2.1 ρ.1))

include hp in
theorem unique_congr : S.Respects (S.uniqueImage a φ) := by
  intro p y y' e h q hq
  obtain ⟨r, hr, x, hx, hxy, hu⟩ := h q hq
  have er := (S.bv.eqv _ _).mono (Site.trans hr hq) e
  refine ⟨r,hr,x,hx,(S.bv.congr_two (φ := φ) hp (S.bv.refl r x) er).mp hxy,?_⟩
  intro z s hs hz
  exact S.bv.trans _ _ _ _ (hu z s hs hz) ((S.bv.eqv _ _).mono hs er)

include hp in
theorem unique_symm : S.InvariantPred (S.uniqueImage a φ) := by
  refine S.upward (S.both (S.mem_pred a) (S.pure_two (φ := φ) hp)) ?_
  intro g hg p y
  apply (S.shift g).dense_pres
  intro q
  have huniq (x : S.HS) :
      S.uniqueAt φ (S.move g x) (S.move g y) ((S.shift g).f q) ↔ S.uniqueAt φ x y q := by
    apply and_congr (hg.2 q x y)
    have key (z : S.HS) :
        ((φ (S.move g x) (S.move g z)).imp (S.bv.eqv (S.move g z) (S.move g y)))
          ((S.shift g).f q) ↔ ((φ x z).imp (S.bv.eqv z y)) q :=
      (S.shift g).transport_imp (fun r => hg.2 r x z) (S.eqv_move g z y) q
    constructor
    · exact fun h z => (key z).mp (h _)
    · intro h w
      obtain ⟨z,rfl⟩ := S.move_onto g w
      exact (key z).mpr (h z)
  constructor
  · rintro ⟨w,hw,hu⟩
    obtain ⟨x,rfl⟩ := S.move_onto g w
    exact ⟨x,(hg.1 q x).mp hw,(huniq x).mp hu⟩
  · rintro ⟨x,hx,hu⟩
    exact ⟨S.move g x,(hg.1 q x).mpr hx,(huniq x).mpr hu⟩

/- Select one representative for each condition and each child whenever
there is an output. These choices need not respect the group action. -/
include hp in
theorem unique_bound : ∃ (I : Type) (k : I → S.HS), S.Bounds (S.uniqueImage a φ) k := by
  let I := {ip : a.val.ix × P // ∃ z, φ (S.kid a ip.1) z ip.2}
  let k (i : I) := Classical.choose i.property
  refine ⟨I,k,?_⟩
  intro p y hy q hq
  obtain ⟨r, hr, x, hx, hxy, hu⟩ := hy q hq
  obtain ⟨t, ht, i, _, hei⟩ := Name.mem_iff.mp hx r (Site.refl r)
  have e : S.bv.eqv x (S.kid a i) t := hei
  have atKid := (S.bv.congr_two (φ := φ) hp e (S.bv.refl t y)).mp ((φ x y).mono ht hxy)
  let j : I := ⟨(i,t), y, atKid⟩
  have selected : φ (S.kid a i) (k j) t := Classical.choose_spec j.property
  have atX := (S.bv.congr_two (φ := φ) hp e (S.bv.refl t (k j))).mpr selected
  exact ⟨t,Site.trans ht hr,j,S.bv.symm t _ _ (hu (k j) t ht atX)⟩

theorem unique_agreement (p : P) (hf : S.bv.functional a φ p) (y : S.HS) :
    S.uniqueImage a φ y p ↔ (Truth.ex fun x => (S.bv.mem x a).and (φ x y)) p := by
  constructor
  · intro h q hq
    obtain ⟨r,hr,x,hx,hy,_⟩ := h q hq
    exact ⟨r,hr,x,hx,hy⟩
  · intro h q hq
    obtain ⟨r,hr,x,hx,hy⟩ := h q hq
    obtain ⟨t,ht,w,_,hw⟩ := hf x r (Site.trans hr hq) hx r (Site.refl r)
    have hyt := (φ x y).mono ht hy
    have ey := hw y t (Site.refl t) hyt
    refine ⟨t,Site.trans ht hr,x,(S.bv.mem x a).mono ht hx,hyt,?_⟩
    intro z u hu hz
    exact S.bv.trans _ _ _ _ (hw z u hu hz)
      (S.bv.symm _ _ _ ((S.bv.eqv _ _).mono hu ey))

include hp in
theorem replacement : ((S.bv.functional a φ).imp (Truth.ex fun b => Truth.all fun y =>
    (S.bv.mem y b).iff (Truth.ex fun x => (S.bv.mem x a).and (φ x y)))) Site.top := by
  obtain ⟨I,k,hk⟩ := S.unique_bound a φ hp
  obtain ⟨b,hb⟩ := S.realize _ (S.unique_congr a φ hp) (S.unique_symm a φ hp) k hk
  intro p _ hf
  apply Truth.intro_ex b
  intro y
  have law (q) (hq : q ≤ p) :=
    (hb q y).trans (S.unique_agreement a φ q ((S.bv.functional a φ).mono hq hf) y)
  exact ⟨fun q hq => (law q hq).mp,fun q hq => (law q hq).mpr⟩


/-- All pure ZF axioms hold at the top condition. -/
theorem zf : S.bv.ZF where
  ext := S.extensionality
  empty := S.empty
  pair := S.pairing
  union := S.union
  power := S.power
  infinity := S.infinity
  foundation := S.foundation
  sep := S.separate
  repl := S.replacement

end ZFF.Force.System
