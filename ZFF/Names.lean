import ZFF.Site

/-!
# Set names and their forced equality

The two directions of the equality test use the same order of the
child arguments. This gives structural recursion on the first name.
The usual symmetric formulation follows from symmetry of the test.
-/
namespace ZFF.Force

inductive Name (P : Type) : Type 1 where
  | node (I : Type) (cond : I → P) (kid : I → Name P)

namespace Name
variable {P : Type}

def ix : Name P → Type
  | .node I _ _ => I

def cond : (x : Name P) → x.ix → P
  | .node _ c _ => c

def kid : (x : Name P) → x.ix → Name P
  | .node _ _ k => k

def map (f : P → P) : Name P → Name P
  | .node I c k => .node I (fun i => f (c i)) (fun i => map f (k i))

theorem map_id (x : Name P) : map id x = x := by
  induction x with
  | node I c k ih =>
    change node I c (fun i => map id (k i)) = _
    rw [funext ih]

theorem map_map (f g : P → P) (x : Name P) : map f (map g x) = map (f ∘ g) x := by
  induction x with
  | node I c k ih =>
    change node I (fun i => f (g (c i))) (fun i => map f (map g (k i))) = _
    rw [funext ih]
    rfl

variable [Site P] {p q : P} {x y z u v : Name P}

private def test : Name P → Name P → P → Prop
  | .node _ c k, y, a =>
    (∀ i b, b ≤ a → b ≤ c i →
       Dense b (fun d => ∃ j, d ≤ y.cond j ∧ test (k i) (y.kid j) d)) ∧
    (∀ j b, b ≤ a → b ≤ y.cond j →
       Dense b (fun d => ∃ i, d ≤ c i ∧ test (k i) (y.kid j) d))

private theorem test_iff :
    test x y p ↔
    (∀ i b, b ≤ p → b ≤ x.cond i →
       Dense b (fun d => ∃ j, d ≤ y.cond j ∧ test (x.kid i) (y.kid j) d)) ∧
    (∀ j b, b ≤ p → b ≤ y.cond j →
       Dense b (fun d => ∃ i, d ≤ x.cond i ∧ test (x.kid i) (y.kid j) d)) := by
  cases x
  rfl

def eqv (x y : Name P) : Truth P where
  holds := test x y
  mono := by
    intro a b ba h
    obtain ⟨l,r⟩ := test_iff.mp h
    exact test_iff.mpr ⟨fun i c t => l i c (Site.trans t ba),
      fun j c t => r j c (Site.trans t ba)⟩
  reg := by
    intro a h
    apply test_iff.mpr
    constructor
    · intro i b ba bi d db
      obtain ⟨e,ed,t⟩ := h d (Site.trans db ba)
      obtain ⟨r,re,w⟩ := (test_iff.mp t).1 i e (Site.refl e)
        (Site.trans ed (Site.trans db bi)) e (Site.refl e)
      exact ⟨r,Site.trans re ed,w⟩
    · intro j b ba bj d db
      obtain ⟨e,ed,t⟩ := h d (Site.trans db ba)
      obtain ⟨r,re,w⟩ := (test_iff.mp t).2 j e (Site.refl e)
        (Site.trans ed (Site.trans db bj)) e (Site.refl e)
      exact ⟨r,Site.trans re ed,w⟩

def mem (x y : Name P) : Truth P where
  holds a := Dense a (fun d => ∃ j, d ≤ y.cond j ∧ eqv x (y.kid j) d)
  mono := fun ba h d db => h d (Site.trans db ba)
  reg := by
    intro a h b ba
    obtain ⟨c,cb,t⟩ := h b ba
    obtain ⟨d,dc,w⟩ := t c (Site.refl c)
    exact ⟨d,Site.trans dc cb,w⟩

theorem mem_iff : mem x y p ↔ Dense p (fun r => ∃ i, r ≤ y.cond i ∧ eqv x (y.kid i) r) :=
  Iff.rfl

private theorem directed :
    eqv x y p ↔
    (∀ i b, b ≤ p → b ≤ x.cond i →
       Dense b (fun d => ∃ j, d ≤ y.cond j ∧ eqv (x.kid i) (y.kid j) d)) ∧
    (∀ j b, b ≤ p → b ≤ y.cond j →
       Dense b (fun d => ∃ i, d ≤ x.cond i ∧ eqv (x.kid i) (y.kid j) d)) :=
  test_iff

theorem refl (x : Name P) (p : P) : eqv x x p := by
  induction x generalizing p with
  | node I c k ih =>
    apply directed.mpr
    constructor <;> intro i b _ bi d db <;>
      exact ⟨d,Site.refl d,i,Site.trans db bi,ih i d⟩

theorem symm (h : eqv x y p) : eqv y x p := by
  induction x generalizing y p with
  | node I c k ih =>
    obtain ⟨l,r⟩ := directed.mp h
    apply directed.mpr
    constructor
    · intro j b t u d db
      obtain ⟨e,ed,i,ei,hij⟩ := r j b t u d db
      exact ⟨e,ed,i,ei,ih i hij⟩
    · intro i b t u d db
      obtain ⟨e,ed,j,ej,hij⟩ := l i b t u d db
      exact ⟨e,ed,j,ej,ih i hij⟩

theorem eqv_iff : eqv x y p ↔
    (∀ i q, q ≤ p → q ≤ x.cond i → mem (x.kid i) y q) ∧
    (∀ j q, q ≤ p → q ≤ y.cond j → mem (y.kid j) x q) := by
  constructor
  · intro h
    exact ⟨(directed.mp h).1,(directed.mp (symm h)).1⟩
  · rintro ⟨l,r⟩
    refine directed.mpr ⟨l,?_⟩
    intro j b t u d db
    obtain ⟨e,ed,i,ei,hji⟩ := mem_iff.mp (r j b t u) d db
    exact ⟨e,ed,i,ei,symm hji⟩

theorem kid_mem (x : Name P) (i : x.ix) (h : p ≤ x.cond i) :
    mem (x.kid i) x p :=
  (eqv_iff.mp (refl x p)).1 i p (Site.refl p) h

theorem trans (h : eqv x y p) (k : eqv y z p) : eqv x z p := by
  induction x generalizing y z p with
  | node I c a ih =>
    obtain ⟨l,r⟩ := directed.mp h
    obtain ⟨u,v⟩ := directed.mp k
    apply directed.mpr
    constructor
    · intro i b bp bi d db
      obtain ⟨e,ed,j,ej,hij⟩ := l i b bp bi d db
      obtain ⟨f,fe,m,fm,hjm⟩ := u j e (Site.trans ed (Site.trans db bp)) ej e (Site.refl e)
      exact ⟨f,Site.trans fe ed,m,fm,ih i ((eqv _ _).mono fe hij) hjm⟩
    · intro m b bp bm d db
      obtain ⟨e,ed,j,ej,hjm⟩ := v m b bp bm d db
      obtain ⟨f,fe,i,fi,hij⟩ := r j e (Site.trans ed (Site.trans db bp)) ej e (Site.refl e)
      exact ⟨f,Site.trans fe ed,i,fi,ih i hij ((eqv _ _).mono fe hjm)⟩

private theorem substitute (h : eqv x y p) (k : eqv u v p) (m : mem x u p) :
    mem y v p := by
  apply mem_iff.mpr
  intro b bp
  obtain ⟨d,db,i,di,hi⟩ := mem_iff.mp m b bp
  have dp := Site.trans db bp
  have k' := (eqv_iff.mp k).1 i d dp di
  obtain ⟨e,ed,j,ej,hj⟩ := mem_iff.mp k' d (Site.refl d)
  exact ⟨e,Site.trans ed db,j,ej,
    trans ((eqv y x).mono (Site.trans ed dp) (symm h)) (trans ((eqv _ _).mono ed hi) hj)⟩

theorem mem_congr (h : eqv x y p) (k : eqv u v p) : mem x u p ↔ mem y v p :=
  ⟨substitute h k,substitute (symm h) (symm k)⟩

theorem ext (h : ∀ z q, q ≤ p → (mem z x q ↔ mem z y q)) : eqv x y p :=
  eqv_iff.mpr ⟨fun i q qp qi => (h _ q qp).mp (kid_mem x i qi),
    fun j q qp qj => (h _ q qp).mpr (kid_mem y j qj)⟩


private theorem image_dense (s : Iso P) {a b : P → Prop}
    (d : Dense p a) (h : ∀ t, a t → b (s.f t)) : Dense (s.f p) b := by
  intro q hq
  rw [← s.right q] at hq
  obtain ⟨t,ht,k⟩ := d _ ((s.ord _ _).mp hq)
  exact ⟨s.f t, (s.right q) ▸ (s.ord _ _).mpr ht,h t k⟩

private theorem image_eqv (s : Iso P) (h : eqv x y p) :
    eqv (map s.f x) (map s.f y) (s.f p) := by
  induction x generalizing y p with
  | node I c k ih =>
    cases y with
    | node J e l =>
      obtain ⟨a,b⟩ := directed.mp h
      apply directed.mpr
      constructor
      · intro i q qp qi
        rw [← s.right q] at qp qi ⊢
        apply image_dense s (a i (s.g q) ((s.ord _ _).mp qp) ((s.ord _ (c i)).mp qi))
        rintro t ⟨j,tj,kij⟩
        exact ⟨j,(s.ord _ _).mpr tj,ih i kij⟩
      · intro j q qp qj
        rw [← s.right q] at qp qj ⊢
        apply image_dense s (b j (s.g q) ((s.ord _ _).mp qp) ((s.ord _ (e j)).mp qj))
        rintro t ⟨i,ti,kij⟩
        exact ⟨i,(s.ord _ _).mpr ti,ih i kij⟩

theorem map_left (s : Iso P) (x : Name P) : map s.g (map s.f x) = x := by
  rw [map_map, show s.g ∘ s.f = id from funext s.left, map_id]

theorem map_right (s : Iso P) (x : Name P) : map s.f (map s.g x) = x := by
  rw [map_map, show s.f ∘ s.g = id from funext s.right, map_id]

theorem map_eqv (s : Iso P) (x y : Name P) (p : P) :
    eqv (map s.f x) (map s.f y) (s.f p) ↔ eqv x y p := by
  refine ⟨fun h => ?_,image_eqv s⟩
  have k := image_eqv s.inv h
  change eqv (map s.g (map s.f x)) (map s.g (map s.f y)) (s.g (s.f p)) at k
  rwa [map_left,map_left,s.left] at k

private theorem image_mem (s : Iso P) (h : mem x y p) :
    mem (map s.f x) (map s.f y) (s.f p) := by
  cases y with
  | node J e l =>
    apply mem_iff.mpr
    apply image_dense s (mem_iff.mp h)
    rintro t ⟨j,tj,hj⟩
    exact ⟨j,(s.ord _ _).mpr tj,image_eqv s hj⟩

theorem map_mem (s : Iso P) (x y : Name P) (p : P) :
    mem (map s.f x) (map s.f y) (s.f p) ↔ mem x y p := by
  refine ⟨fun h => ?_,image_mem s⟩
  have k := image_mem s.inv h
  change mem (map s.g (map s.f x)) (map s.g (map s.f y)) (s.g (s.f p)) at k
  rwa [map_left,map_left,s.left] at k

end Name
end ZFF.Force
