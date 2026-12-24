import ZFF.Theory

/-!
The external map is never used as a parameter of pure Separation.
A set R presents an undirected graph with loops by testing pair membership.
Arbitrary junk in R is ignored. The hypothesis only asks for transport
of these graphs on the two point domains, in both directions.
-/
namespace ZFF
universe u
variable {M : Type u} {B : Base M} {S : M}

def Edge (B : Base M) (R x y : M) : Prop :=
  ∃ p, B.mem p R ∧ Pair B x y p

structure Comparison (B : Base M) (S : M) where
  f : M → M
  range : ∀ x, B.mem x S → Sub B (f x) S
  inject : ∀ x y, B.mem x S → B.mem y S → f x = f y → x = y
  onto : ∀ y, Sub B y S → ∃ x, B.mem x S ∧ f x = y
  forward : ∀ R, ∃ Q, ∀ x y, B.mem x S → B.mem y S →
    (Edge B Q (f x) (f y) ↔ Edge B R x y)
  backward : ∀ Q, ∃ R, ∀ x y, B.mem x S → B.mem y S →
    (Edge B R x y ↔ Edge B Q (f x) (f y))

theorem pair_ext (z : ZF B) {a b p q : M}
    (hp : Pair B a b p) (hq : Pair B a b q) : p = q :=
  z.ext p q fun t => (hp t).trans (hq t).symm

theorem sides {x y p : M} (h : Pair B x y p) :
    B.mem x p ∧ B.mem y p :=
  ⟨(h x).mpr (.inl rfl), (h y).mpr (.inr rfl)⟩

theorem pair_subset {x y p T : M} (h : Pair B x y p)
    (hx : B.mem x T) (hy : B.mem y T) : Sub B p T := by
  intro w hw
  rcases (h w).mp hw with rfl | rfl
  · exact hx
  · exact hy

/-- Any unary set is the diagonal of a represented graph. -/
theorem diagonalGraph (z : ZF B) (A : M) :
    ∃ R, ∀ x, Edge B R x x ↔ B.mem x A := by
  obtain ⟨P,hP⟩ := z.power A
  refine ⟨P, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨p,hp,h⟩
    exact (hP p).mp hp x (sides h).1
  · intro hx
    obtain ⟨p,h⟩ := z.pair x x
    exact ⟨p, (hP p).mpr (pair_subset h hx hx), h⟩

/-- Extract the diagonal on an arbitrary internal domain T. -/
theorem diagonalSet (z : ZF B) (T R : M) :
    ∃ A, ∀ x, B.mem x A ↔ B.mem x T ∧ Edge B R x x := by
  apply z.sep T (fun x => Edge B R x x)
  exact .ex (.and (.mem .v0 (.param R)) (.pair .v1 .v1 .v0))

theorem overlapGraph (z : ZF B) (T : M) :
    ∃ Q, ∀ x y, B.mem x T → B.mem y T →
      (Edge B Q x y ↔ Overlap B x y) := by
  obtain ⟨P,hP⟩ := z.power T
  obtain ⟨Q,hQ⟩ := z.filterOverlap P
  refine ⟨Q, fun x y hx hy => ⟨?_, ?_⟩⟩
  · rintro ⟨p, hp, hxy⟩
    obtain ⟨_, a,b,hab,c,ca,cb⟩ := (hQ p).mp hp
    refine ⟨c, ?_, ?_⟩
    · rcases (hab x).mp (sides hxy).1 with e | e
      · exact e.symm ▸ ca
      · exact e.symm ▸ cb
    · rcases (hab y).mp (sides hxy).2 with e | e
      · exact e.symm ▸ ca
      · exact e.symm ▸ cb
  · intro ho
    obtain ⟨p,h⟩ := z.pair x y
    exact ⟨p, (hQ p).mpr ⟨(hP p).mpr (pair_subset h hx hy), x,y,h,ho⟩, h⟩

namespace Comparison
variable (C : Comparison B S)

/-- Totalizing f off S is for convenience only. Its graph has exact domain S. -/
def graph (x y : M) : Prop := B.mem x S ∧ C.f x = y

theorem image (z : ZF B) {A : M} (ha : Sub B A S) :
    ∃ D, ∀ y, B.mem y D ↔ ∃ x, B.mem x A ∧ C.graph x y := by
  obtain ⟨P,hP⟩ := z.power S
  obtain ⟨R,hR⟩ := diagonalGraph z A
  obtain ⟨Q,hQ⟩ := C.forward R
  obtain ⟨D,hD⟩ := diagonalSet z P Q
  refine ⟨D, fun y => ⟨?_, ?_⟩⟩
  · intro hy
    obtain ⟨hyP, he⟩ := (hD y).mp hy
    obtain ⟨x,hx,rfl⟩ := C.onto y ((hP y).mp hyP)
    exact ⟨x, (hR x).mp ((hQ x x hx hx).mp he), hx, rfl⟩
  · rintro ⟨x,hxa,hx,rfl⟩
    exact (hD _).mpr ⟨(hP _).mpr (C.range x (ha x hxa)),
      (hQ x x hx hx).mpr ((hR x).mpr hxa)⟩

theorem preimage (z : ZF B) (D : M) :
    ∃ A, ∀ x, B.mem x A ↔ B.mem x S ∧ B.mem (C.f x) D := by
  obtain ⟨Q,hQ⟩ := diagonalGraph z D
  obtain ⟨R,hR⟩ := C.backward Q
  obtain ⟨A,hA⟩ := diagonalSet z S R
  refine ⟨A, fun x => (hA x).trans ?_⟩
  exact ⟨fun ⟨h,e⟩ => ⟨h,(hQ _).mp ((hR x x h h).mp e)⟩,
         fun ⟨h,e⟩ => ⟨h,(hR x x h h).mpr ((hQ _).mpr e)⟩⟩

theorem unions (z : ZF B) (A : M) (ha : Sub B A S) :
    ∃ D, ∀ y, B.mem y D ↔ ∃ x u, B.mem x A ∧ C.graph x u ∧ B.mem y u := by
  obtain ⟨J,hJ⟩ := C.image z ha
  obtain ⟨D,hD⟩ := z.union J
  refine ⟨D, fun y => (hD y).trans ⟨?_,?_⟩⟩
  · rintro ⟨u,hu,hy⟩
    obtain ⟨x,hx,hg⟩ := (hJ u).mp hu
    exact ⟨x,u,hx,hg,hy⟩
  · rintro ⟨x,u,hx,hg,hy⟩
    exact ⟨u,(hJ u).mpr ⟨x,hx,hg⟩,hy⟩

theorem composition (z : ZF B) (A D : M) (ha : Sub B A S) (hd : Sub B D S) :
    ∃ R, ∀ c, B.mem c R ↔ ∃ a b u v w,
      B.mem a A ∧ B.mem b D ∧ C.graph a u ∧ C.graph b v ∧ C.graph c w ∧
      ∃ x y t, Pair B x y u ∧ Pair B y t v ∧ Pair B x t w := by
  obtain ⟨P,hP⟩ := z.power S
  obtain ⟨U,hU⟩ := C.image z ha
  obtain ⟨V,hV⟩ := C.image z hd
  obtain ⟨Q,hQ⟩ := z.compose P U V
  obtain ⟨R,hR⟩ := C.preimage z Q
  refine ⟨R, fun c => (hR c).trans ⟨?_,?_⟩⟩
  · rintro ⟨hc,hw⟩
    obtain ⟨_,u,v,hu,hv,pairs⟩ := (hQ _).mp hw
    obtain ⟨a,hA,hau⟩ := (hU u).mp hu
    obtain ⟨b,hD,hbv⟩ := (hV v).mp hv
    exact ⟨a,b,u,v,C.f c,hA,hD,hau,hbv,⟨hc,rfl⟩,pairs⟩
  · rintro ⟨a,b,u,v,w,hA,hD,hau,hbv,⟨hc,rfl⟩,pairs⟩
    exact ⟨hc, (hQ _).mpr ⟨(hP _).mpr (C.range c hc),u,v,
        (hU _).mpr ⟨a,hA,hau⟩, (hV _).mpr ⟨b,hD,hbv⟩,pairs⟩⟩

theorem intersection (z : ZF B) :
    ∃ J, ∀ x, B.mem x J ↔ ∃ y a b, C.graph x y ∧ Pair B a b y ∧
      ∃ u v, C.graph a u ∧ C.graph b v ∧ ∃ c, B.mem c u ∧ B.mem c v := by
  obtain ⟨P,hP⟩ := z.power S
  obtain ⟨Q,hQ⟩ := overlapGraph z P
  obtain ⟨R,hR⟩ := C.backward Q
  -- The relation R may contain nonpairs. Remove them by F-free separation.
  obtain ⟨T,hT⟩ := z.sep R (fun p => ∃ a b, Pair B a b p)
    (.ex (.ex (.pair .v1 .v0 .v2)))
  obtain ⟨J,hJ⟩ := C.preimage z T
  refine ⟨J, fun x => (hJ x).trans ⟨?_,?_⟩⟩
  · rintro ⟨hx,ht⟩
    obtain ⟨hr,a,b,hp⟩ := (hT _).mp ht
    have ha := C.range x hx a (sides hp).1
    have hb := C.range x hx b (sides hp).2
    have he := (hR a b ha hb).mp ⟨_, hr, hp⟩
    have ho := (hQ _ _ ((hP _).mpr (C.range a ha)) ((hP _).mpr (C.range b hb))).mp he
    exact ⟨_, a,b,⟨hx,rfl⟩,hp,_,_,⟨ha,rfl⟩,⟨hb,rfl⟩,ho⟩
  · rintro ⟨y,a,b,⟨hx,rfl⟩,hp,u,v,⟨ha,rfl⟩,⟨hb,rfl⟩,ho⟩
    have he := (hQ _ _ ((hP _).mpr (C.range a ha)) ((hP _).mpr (C.range b hb))).mpr ho
    obtain ⟨p,hpr,hpp⟩ := (hR a b ha hb).mpr he
    have hr : B.mem (C.f x) R := (pair_ext z hpp hp) ▸ hpr
    exact ⟨hx, (hT _).mpr ⟨hr,a,b,hp⟩⟩

theorem models (z : ZF B) : Models B S C.graph where
  zf := z
  D x := ⟨fun ⟨_,h,_⟩ => h, fun h => ⟨C.f x,h,rfl⟩⟩
  CD x y h := h.2 ▸ C.range x h.1
  I a b c d hab hcd := by
    obtain ⟨ha,rfl⟩ := hab
    obtain ⟨hc,rfl⟩ := hcd
    exact ⟨congrArg C.f, C.inject a c ha hc⟩
  Surj y := C.onto y
  U := C.unions z
  UC := C.composition z
  UIRS := C.intersection z

theorem hasModel (z : ZF B) (c : Comparison B S) : HasModel.{u} :=
  ⟨M,B,S,c.graph,c.models z⟩

end Comparison
end ZFF
