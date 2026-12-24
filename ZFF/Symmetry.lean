import ZFF.Names
import ZFF.System
import ZFF.Decisive

namespace ZFF.Force.System
variable {P : Type} [Site P] (S : System P)

def good : Name P → Prop
  | .node I c k =>
    S.often (fun g => ∀ p, Name.eqv (Name.map (S.shift g).f (.node I c k)) (.node I c k) p)
    ∧ ∀ i, good (k i)

abbrev HS := {x : Name P // S.good x}

theorem good_iff (x : Name P) : S.good x ↔
    S.often (fun g => ∀ p, Name.eqv (Name.map (S.shift g).f x) x p) ∧
    ∀ i, S.good (x.kid i) := by cases x; rfl

theorem good_map (g : S.G) (x : Name P) (h : S.good x) :
    S.good (Name.map (S.shift g).f x) := by
  induction x with
  | node I c k ih =>
    obtain ⟨hs,hk⟩ := (S.good_iff _).mp h
    apply (S.good_iff _).mpr
    refine ⟨S.upward (S.conj g hs) ?_,fun i => ih i (hk i)⟩
    intro j e p
    let s := S.shift g
    have y := (Name.map_eqv s _ _ _).mpr (e (s.g p))
    rw [s.right,Name.map_map] at y
    rw [Name.map_map]
    have cg : s.f ∘ (S.shift (S.mul (S.inv g) (S.mul j g))).f =
        (S.shift j).f ∘ (S.shift g).f := by
      funext t
      simp only [s,Function.comp_apply,S.shift_mul,S.shift_inv,Iso.right]
    rw [cg] at y
    exact y

def move (g : S.G) (x : S.HS) : S.HS :=
  ⟨Name.map (S.shift g).f x.val,S.good_map g _ x.property⟩

def bv : BV P S.HS where
  eqv x y := Name.eqv x.val y.val
  mem x y := Name.mem x.val y.val
  refl p x := Name.refl x.val p
  symm _ _ _ := Name.symm
  trans _ _ _ _ := Name.trans
  mem_congr _ _ _ _ _ h k := (Name.mem_congr h k).mp

theorem support (x : S.HS) : S.often (fun g => ∀ p, S.bv.eqv (S.move g x) x p) :=
  ((S.good_iff x.val).mp x.property).1

def kid (x : S.HS) (i : x.val.ix) : S.HS :=
  ⟨x.val.kid i, ((S.good_iff x.val).mp x.property).2 i⟩

theorem eqv_move (g : S.G) (x y : S.HS) (p : P) :
    S.bv.eqv (S.move g x) (S.move g y) ((S.shift g).f p) ↔ S.bv.eqv x y p :=
  Name.map_eqv (S.shift g) x.val y.val p

theorem mem_move (g : S.G) (x y : S.HS) (p : P) :
    S.bv.mem (S.move g x) (S.move g y) ((S.shift g).f p) ↔ S.bv.mem x y p :=
  Name.map_mem (S.shift g) x.val y.val p

theorem move_mul (g h : S.G) (x : S.HS) :
    S.move (S.mul g h) x = S.move g (S.move h x) := by
  apply Subtype.ext
  change Name.map _ x.val = Name.map _ (Name.map _ x.val)
  rw [Name.map_map,show (S.shift (S.mul g h)).f = (S.shift g).f ∘ (S.shift h).f
    from funext (S.shift_mul g h)]

theorem move_unit (x : S.HS) : S.move S.unit x = x := by
  apply Subtype.ext
  change Name.map (S.shift S.unit).f x.val = x.val
  rw [show (S.shift S.unit).f = id from funext S.shift_unit,Name.map_id]

theorem move_right (g : S.G) (x : S.HS) : S.move g (S.move (S.inv g) x) = x := by
  apply Subtype.ext
  change Name.map _ (Name.map _ x.val) = x.val
  rw [show (S.shift (S.inv g)).f = (S.shift g).g from funext (S.shift_inv g),
    Name.map_right]

theorem move_left (g : S.G) (x : S.HS) : S.move (S.inv g) (S.move g x) = x := by
  apply Subtype.ext
  change Name.map _ (Name.map _ x.val) = x.val
  rw [show (S.shift (S.inv g)).f = (S.shift g).g from funext (S.shift_inv g),
    Name.map_left]

theorem move_onto (g : S.G) (y : S.HS) : ∃ x, S.move g x = y :=
  ⟨_,S.move_right g y⟩

def mk {I : Type} (c : I → P) (k : I → S.HS)
    (h : S.often (fun g => ∀ p, Name.eqv
      (Name.map (S.shift g).f (Name.node I c (fun i => (k i).val)))
      (Name.node I c (fun i => (k i).val)) p)) : S.HS :=
  ⟨.node I c (fun i => (k i).val),(S.good_iff _).mpr ⟨h,fun i => (k i).property⟩⟩

def hit {I : Type} (c : I → P) (k : I → S.HS) (p : P) (x : S.HS) :=
  Dense p (fun r => ∃ i, r ≤ c i ∧ S.bv.eqv x (k i) r)

def invariant {I : Type} (c : I → P) (k : I → S.HS) : Prop :=
  S.often (fun g => ∀ (p : P) (x : S.HS), S.hit c k p x ↔
    S.hit c k ((S.shift g).f p) (S.move g x))

def gather {I : Type} (c : I → P) (k : I → S.HS) (h : S.invariant c k) : S.HS := by
  apply S.mk c k
  apply S.upward h
  intro g hg p
  let a := Name.node I c (fun i => (k i).val)
  let s := S.shift g
  have equiv (x : S.HS) (q : P) : Name.mem x.val (Name.map s.f a) q ↔ Name.mem x.val a q := by
    obtain ⟨y,rfl⟩ := S.move_onto g x
    have t := (Name.map_mem s y.val a (s.g q)).trans (hg (s.g q) y)
    rw [s.right] at t
    exact t
  apply Name.eqv_iff.mpr
  exact ⟨fun i q _ hq => (equiv (S.move g (k i)) q).mp
        (Name.kid_mem (Name.map s.f a) i hq),
    fun i q _ hq => (equiv (k i) q).mpr (Name.kid_mem a i hq)⟩

theorem mem_gather {I : Type} (c : I → P) (k : I → S.HS)
    (h : S.invariant c k) (p : P) (x : S.HS) :
    S.bv.mem x (S.gather c k h) p ↔ S.hit c k p x := Iff.rfl

end ZFF.Force.System
