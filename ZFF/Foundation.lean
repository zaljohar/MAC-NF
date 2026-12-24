import ZFF.Names
import ZFF.RealizeName
import ZFF.Symmetry
import ZFF.BVZF

/-!
# Basic Boolean-valued set axioms

An edge in the name tree gives a strictly smaller tree for the recursion
used in Foundation. The finite ordinals have one child for each smaller
natural number, and the name for ω collects them at the top condition.
-/
namespace ZFF.Force

namespace Name
variable {P : Type} [Site P]

theorem minimal (good : Name P → Prop) (hered : ∀ x, good x → ∀ i, good (x.kid i))
    (a x : Name P) (hx : good x) (p : P) (h : mem x a p) :
    ∃ q, q ≤ p ∧ ∃ y, good y ∧ mem y a q ∧
      ∀ r, r ≤ q → ∀ z, mem z y r → mem z a r → False := by
  induction x generalizing p with
  | node I c k ih =>
    by_cases small : ∃ q, q ≤ p ∧ ∃ i, mem (k i) a q
    · obtain ⟨q,qp,i,m⟩ := small
      obtain ⟨r,rq,w⟩ := ih i (hered _ hx i) _ m
      exact ⟨r,Site.trans rq qp,w⟩
    refine ⟨p,Site.refl p,_,hx,h,?_⟩
    intro r rp z hzy hza
    obtain ⟨s,sr,i,_,e⟩ := mem_iff.mp hzy r (Site.refl r)
    exact small ⟨s,Site.trans sr rp,i,(mem_congr e (refl a s)).mp ((mem z a).mono sr hza)⟩

def numeral (P : Type) [Site P] (n : Nat) : Name P :=
  node (Fin n) (fun _ => Site.top) (fun i => numeral P i.val)
termination_by n
decreasing_by exact i.isLt

def omegaName (P : Type) [Site P] : Name P := node Nat (fun _ => Site.top) (numeral P)

theorem numeral_map (s : Iso P) (n : Nat) :
    map s.f (numeral P n) = numeral P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [numeral,map]
    congr 1
    · exact funext fun _ => s.top
    · exact funext fun i => ih i.val i.isLt

theorem omega_map (s : Iso P) : map s.f (omegaName P) = omegaName P := by
  rw [omegaName,map]
  congr 1
  · exact funext fun _ => s.top
  · exact funext (numeral_map s)

theorem mem_numeral {z : Name P} {n : Nat} {p : P} :
    mem z (numeral P n) p ↔ Dense p (fun r => ∃ i : Fin n, eqv z (numeral P i.val) r) := by
  rw [numeral,mem_iff]
  constructor
  · intro h q qp
    obtain ⟨r,rq,i,_,e⟩ := h q qp
    exact ⟨r,rq,i,e⟩
  · intro h q qp
    obtain ⟨r,rq,i,e⟩ := h q qp
    exact ⟨r,rq,i,Site.le_top r,e⟩

theorem mem_lt (p : P) {m n : Nat} (h : m < n) : mem (numeral P m) (numeral P n) p :=
  mem_numeral.mpr fun q _ => ⟨q,Site.refl q,⟨m,h⟩,refl _ _⟩

theorem omega_mem (p : P) (n : Nat) : mem (numeral P n) (omegaName P) p :=
  kid_mem (omegaName P) n (Site.le_top p)

theorem numeral_empty (x : Name P) (p : P) : ¬mem x (numeral P 0) p := by
  intro h
  obtain ⟨_,_,i,_⟩ := mem_numeral.mp h p (Site.refl p)
  exact Fin.elim0 i

theorem numeral_succ (z x : Name P) (n : Nat) {p : P} (h : eqv x (numeral P n) p) :
    mem z (numeral P (n+1)) p ↔ ((mem z x).or (eqv z x)) p := by
  constructor
  · intro m q qp
    obtain ⟨r,rq,i,e⟩ := mem_numeral.mp m q qp
    have hx := (eqv _ _).mono (Site.trans rq qp) h
    refine ⟨r,rq,?_⟩
    by_cases hi : i.val = n
    · rw [hi] at e
      exact .inr (trans e (symm hx))
    · have k := i.isLt
      exact .inl ((mem_congr (symm e) (symm hx)).mp (mem_lt r (by omega)))
  · intro m
    apply (mem z (numeral P (n+1))).reg
    intro q qp
    obtain ⟨r,rq,hr⟩ := m q qp
    have hx := (eqv _ _).mono (Site.trans rq qp) h
    rcases hr with hz|hz
    · have e := (mem_congr (refl z r) hx).mp hz
      obtain ⟨t,tr,i,k⟩ := mem_numeral.mp e r (Site.refl r)
      exact ⟨t,Site.trans tr rq,(mem_congr (symm k) (refl _ _)).mp
        (mem_lt t (Nat.lt_succ_of_lt i.isLt))⟩
    · exact ⟨r,rq,(mem_congr (symm (trans hz hx)) (refl _ _)).mp
        (mem_lt r (Nat.lt_succ_self n))⟩

end Name

namespace System
variable {P : Type} [Site P] (S : System P)

def unordered (a b : S.HS) : S.HS := by
  let k : Bool → S.HS := fun i => if i then a else b
  apply S.mk (fun _ => Site.top) k
  apply S.upward (S.both (S.support a) (S.support b))
  intro g h p
  let s := S.shift g
  let t := Name.node Bool (fun _ => Site.top) (fun i => (k i).val)
  have fixed (i : Bool) (q : P) :
      Name.eqv (Name.map s.f (k i).val) (k i).val q := by
    cases i
    · exact h.2 q
    · exact h.1 q
  apply Name.eqv_iff.mpr
  constructor
  · intro i q _ _
    exact (Name.mem_congr (fixed i q) (Name.refl t q)).mpr
      (Name.kid_mem t i (Site.le_top q))
  · intro i q _ _
    have ht : q ≤ s.f Site.top := by rw [s.top]; exact Site.le_top q
    exact (Name.mem_congr (fixed i q) (Name.refl (Name.map s.f t) q)).mp
      (Name.kid_mem (Name.map s.f t) i ht)

theorem unordered_move (g : S.G) (a b : S.HS) :
    S.move g (S.unordered a b) = S.unordered (S.move g a) (S.move g b) := by
  apply Subtype.ext
  change Name.node Bool (fun _ => (S.shift g).f Site.top)
    (fun i => Name.map (S.shift g).f (if i then a else b).val) =
    Name.node Bool (fun _ => Site.top) (fun i => (if i then S.move g a else S.move g b).val)
  congr 1
  · exact funext fun _ => (S.shift g).top
  · funext i; cases i <;> rfl

theorem mem_unordered (a b z : S.HS) (p : P) :
    S.bv.mem z (S.unordered a b) p ↔ ((S.bv.eqv z a).or (S.bv.eqv z b)) p := by
  constructor
  · intro h q qp
    obtain ⟨r,rq,i,_,e⟩ := Name.mem_iff.mp h q qp
    refine ⟨r,rq,?_⟩
    change Bool at i
    cases i
    · exact Or.inr e
    · exact Or.inl e
  · intro h
    apply Name.mem_iff.mpr
    intro q qp
    obtain ⟨r,rq,hz|hz⟩ := h q qp
    · exact ⟨r,rq,true,Site.le_top r,hz⟩
    · exact ⟨r,rq,false,Site.le_top r,hz⟩

theorem unordered_spec (a b : S.HS) (p : P) : S.bv.pair a b (S.unordered a b) p :=
  fun z => ⟨fun q _ => (S.mem_unordered a b z q).mp, fun q _ => (S.mem_unordered a b z q).mpr⟩

theorem pairing (a b : S.HS) : (Truth.ex fun x => S.bv.pair a b x) Site.top :=
  Truth.intro_ex (S.unordered a b) (S.unordered_spec a b _)

theorem extensionality (x y : S.HS) :
    ((Truth.all fun z => (S.bv.mem z x).iff (S.bv.mem z y)).imp
      (S.bv.eqv x y)) Site.top := by
  intro p _ h
  apply Name.eqv_iff.mpr
  exact ⟨fun i q qp qi => (h (S.kid x i)).1 q qp (Name.kid_mem x.val i qi),
    fun j q qp qj => (h (S.kid y j)).2 q qp (Name.kid_mem y.val j qj)⟩

theorem foundation (a : S.HS) :
    ((Truth.ex fun y => S.bv.mem y a).imp
      (Truth.ex fun x => (S.bv.mem x a).and (S.bv.overlap x a).neg)) Site.top := by
  intro p _ h q qp
  obtain ⟨r,rq,x,hx⟩ := h q qp
  obtain ⟨t,tr,y,gy,hy,minimal⟩ := Name.minimal S.good
    (fun z gz => ((S.good_iff z).mp gz).2) a.val x.val x.property r hx
  refine ⟨t,Site.trans tr rq,⟨y,gy⟩,hy,?_⟩
  intro s st hu
  obtain ⟨w,ws,z,hz⟩ := hu s (Site.refl s)
  exact minimal w (Site.trans ws st) z.val hz.1 hz.2


theorem numeral_good (n : Nat) : S.good (Name.numeral P n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply (S.good_iff _).mpr
    refine ⟨S.upward S.full ?_,?_⟩
    · intro g _ p
      rw [Name.numeral_map]
      exact Name.refl _ _
    · rw [Name.numeral]
      exact fun i => ih i.val i.isLt

def numeral (n : Nat) : S.HS := ⟨Name.numeral P n,S.numeral_good n⟩

def omegaName : S.HS :=
  ⟨Name.omegaName P, (S.good_iff _).mpr ⟨S.upward S.full (by
    intro g _ p
    rw [Name.omega_map]
    exact Name.refl _ _), fun n => S.numeral_good n⟩⟩

theorem empty : (Truth.ex fun a => Truth.all fun x => (S.bv.mem x a).neg) Site.top := by
  refine Truth.intro_ex (S.numeral 0) ?_
  intro x p _ h
  exact Name.numeral_empty x.val p h

theorem infinity : (Truth.ex fun i =>
    (Truth.ex fun e => (S.bv.mem e i).and (Truth.all fun x => (S.bv.mem x e).neg)).and
      (Truth.all fun x => (S.bv.mem x i).imp (Truth.ex fun y => (S.bv.mem y i).and
        (Truth.all fun z => (S.bv.mem z y).iff ((S.bv.mem z x).or (S.bv.eqv z x)))))) Site.top := by
  refine Truth.intro_ex S.omegaName ⟨Truth.intro_ex (S.numeral 0) ⟨Name.omega_mem _ _,?_⟩,?_⟩
  · intro x p _ h
    exact Name.numeral_empty x.val p h
  · intro x p _ h q qp
    obtain ⟨r,rq,n,_,e⟩ := Name.mem_iff.mp h q qp
    change Nat at n
    refine ⟨r,rq,S.numeral (n+1),Name.omega_mem _ _,?_⟩
    intro z
    have law (d : P) (dr : d ≤ r) :=
      Name.numeral_succ z.val x.val n ((Name.eqv _ _).mono dr e)
    exact ⟨fun d dr => (law d dr).mp,fun d dr => (law d dr).mpr⟩


private def unionPred (a y : S.HS) : Truth P :=
  Truth.ex fun x => (S.bv.mem x a).and (S.bv.mem y x)

private theorem union_respects (a : S.HS) : S.Respects (S.unionPred a) := by
  intro p y z yz h q qp
  obtain ⟨r,rq,x,hx,hy⟩ := h q qp
  exact ⟨r,rq,x,hx,S.bv.mem_congr r y z x x
    ((S.bv.eqv y z).mono (Site.trans rq qp) yz) (S.bv.refl r x) hy⟩

private theorem union_invariant (a : S.HS) : S.InvariantPred (S.unionPred a) := by
  apply S.upward (S.mem_pred a)
  intro g hg p y
  let s := S.shift g
  constructor
  · intro h q qp
    obtain ⟨r,rq,z,hz⟩ := h (s.f q) ((s.ord q p).mpr qp)
    obtain ⟨x,rfl⟩ := S.move_onto g z
    have le := (s.ord (s.g r) q).mp (by rwa [s.right])
    have h' := and_congr (hg (s.g r) x) (S.mem_move g y x (s.g r))
    change (S.bv.mem (S.move g x) a (s.f (s.g r)) ∧
      S.bv.mem (S.move g y) (S.move g x) (s.f (s.g r))) ↔ _ at h'
    rw [s.right] at h'
    exact ⟨s.g r,le,x,h'.mp hz⟩
  · intro h q qp
    obtain ⟨r,rq,x,hx,hy⟩ := h (s.g q) (by
      apply (s.ord _ _).mp
      rwa [s.right])
    have le := (s.ord r (s.g q)).mpr rq
    rw [s.right] at le
    exact ⟨s.f r,le,S.move g x,(hg r x).mpr hx,(S.mem_move g y x r).mpr hy⟩

theorem union (a : S.HS) :
    (Truth.ex fun b => Truth.all fun y => (S.bv.mem y b).iff
      (Truth.ex fun x => (S.bv.mem x a).and (S.bv.mem y x))) Site.top := by
  let I := Σ i : a.val.ix, (S.kid a i).val.ix
  let k (i : I) := S.kid (S.kid a i.1) i.2
  have bnd : S.Bounds (S.unionPred a) k := by
    intro p y h q qp
    obtain ⟨r,rq,x,hx,hy⟩ := h q qp
    obtain ⟨t,tr,i,_,hi⟩ := Name.mem_iff.mp hx r (Site.refl r)
    have e := (Name.mem_congr (Name.refl y.val t) hi).mp ((S.bv.mem y x).mono tr hy)
    obtain ⟨v,vt,j,_,hj⟩ := Name.mem_iff.mp e t (Site.refl t)
    exact ⟨v,Site.trans vt (Site.trans tr rq),⟨i,j⟩,hj⟩
  obtain ⟨b,hb⟩ := S.realize (S.unionPred a) (S.union_respects a) (S.union_invariant a) k bnd
  exact S.intro_set b hb

end System
end ZFF.Force
