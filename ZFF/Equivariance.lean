import ZFF.BVZF
import ZFF.Symmetry

namespace ZFF.Force
variable {P : Type} [Site P]

namespace Iso
variable (s : Iso P)

theorem dense_pres {f g : P → Prop} (h : ∀ p, f (s.f p) ↔ g p) (p : P) :
    Dense (s.f p) f ↔ Dense p g := by
  constructor
  · intro d q hq
    obtain ⟨r,hr,e⟩ := d (s.f q) ((s.ord q p).mpr hq)
    refine ⟨s.g r,(s.ord _ _).mp ?_,(h _).mp ?_⟩
    · rwa [s.right]
    · rwa [s.right]
  · intro d q hq
    have k : s.g q ≤ p := (s.ord _ _).mp (by rwa [s.right])
    obtain ⟨r,hr,e⟩ := d _ k
    refine ⟨s.f r,?_,(h _).mpr e⟩
    have t := (s.ord _ _).mpr hr
    rwa [s.right] at t

theorem transport_imp {f g a b : Truth P}
    (h : ∀ p, f (s.f p) ↔ a p) (k : ∀ p, g (s.f p) ↔ b p) (p : P) :
    (f.imp g) (s.f p) ↔ (a.imp b) p := by
  constructor
  · intro t q hq z
    exact (k q).mp (t _ ((s.ord q p).mpr hq) ((h _).mpr z))
  · intro t q hq z
    rw [← s.right q] at hq z ⊢
    exact (k _).mpr (t _ ((s.ord _ _).mp hq) ((h _).mp z))

end Iso
namespace System
variable (S : System P)

def shiftCtx (g : S.G) : ∀ n, Ctx S.HS n → Ctx S.HS n
  | 0, _ => PUnit.unit
  | n+1, r => (S.move g r.1, shiftCtx g n r.2)

theorem term_shift {n : Nat} {t : Ctx S.HS n → S.HS} (ht : Term n t) :
    S.often (fun g => ∀ (p : P) r, S.bv.eqv (t (S.shiftCtx g n r))
      (S.move g (t r)) p) := by
  induction ht with
  | param a => exact S.upward (S.support a) (fun _ h p _ => Name.symm (h p))
  | here => exact S.upward S.full (fun _ _ p _ => Name.refl _ p)
  | up ht ih => exact S.upward ih fun _ h p r => h p r.2

theorem pure_shift {n : Nat} {φ : Ctx S.HS n → Truth P} (h : S.bv.Pure n φ) :
    S.often (fun g => ∀ r p, φ (S.shiftCtx g n r) ((S.shift g).f p) ↔ φ r p) := by
  induction h with
  | mem hs ht =>
    refine S.upward (S.both (S.term_shift hs) (S.term_shift ht)) ?_
    intro g e r p
    exact (Name.mem_congr (e.1 _ r) (e.2 _ r)).trans (S.mem_move g _ _ p)
  | eq hs ht =>
    refine S.upward (S.both (S.term_shift hs) (S.term_shift ht)) ?_
    intro g e r p
    apply Iff.trans _ (S.eqv_move g _ _ p)
    exact ⟨fun k => Name.trans (Name.symm (e.1 _ r)) (Name.trans k (e.2 _ r)),
      fun k => Name.trans (e.1 _ r) (Name.trans k (Name.symm (e.2 _ r)))⟩
  | and _ _ ih ik =>
    exact S.upward (S.both ih ik) fun _ e r p => and_congr (e.1 r p) (e.2 r p)
  | or _ _ ih ik =>
    refine S.upward (S.both ih ik) ?_
    intro g e r p
    exact (S.shift g).dense_pres (fun q => or_congr (e.1 r q) (e.2 r q)) p
  | imp _ _ ih ik =>
    exact S.upward (S.both ih ik) fun g e r p =>
      (S.shift g).transport_imp (e.1 r) (e.2 r) p
  | iff _ _ ih ik =>
    exact S.upward (S.both ih ik) fun g e r p =>
      and_congr ((S.shift g).transport_imp (e.1 r) (e.2 r) p)
        ((S.shift g).transport_imp (e.2 r) (e.1 r) p)
  | neg _ ih =>
    refine S.upward ih ?_
    intro g e r p
    apply (S.shift g).transport_imp (e r)
    exact fun _ => Iff.rfl
  | ex _ ih =>
    refine S.upward ih ?_
    intro g e r p
    apply (S.shift g).dense_pres
    intro q
    constructor
    · rintro ⟨y,t⟩
      obtain ⟨x,rfl⟩ := S.move_onto g y
      exact ⟨x,(e (x,r) q).mp t⟩
    · rintro ⟨x,t⟩
      exact ⟨_,(e (x,r) q).mpr t⟩
  | all _ ih =>
    refine S.upward ih ?_
    intro g e r p
    constructor
    · exact fun t x => (e (x,r) p).mp (t _)
    · intro t y
      obtain ⟨x,rfl⟩ := S.move_onto g y
      exact (e (x,r) p).mpr (t x)

theorem pure_one {φ : S.HS → Truth P} (hw : S.bv.Pure 1 (fun ρ => φ ρ.1)) :
    S.often (fun g => ∀ p x, φ (S.move g x) ((S.shift g).f p) ↔ φ x p) :=
  S.upward (S.pure_shift hw) fun _ h p x => h (x,PUnit.unit) p

theorem pure_two {φ : S.HS → S.HS → Truth P}
    (hw : S.bv.Pure 2 (fun ρ => φ ρ.2.1 ρ.1)) :
    S.often (fun g => ∀ p x y,
      φ (S.move g x) (S.move g y) ((S.shift g).f p) ↔ φ x y p) :=
  S.upward (S.pure_shift hw) fun _ h p x y => h (y,x,PUnit.unit) p

end System
end ZFF.Force
