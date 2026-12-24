import ExactMac.MacF
import ExactMac.Splitting
import ExactMac.BackForth
import BoffaF.OriginalNF

/-!
# Combining a model of Mac with an abstract solution of the seven clauses

This is the transfer lemma of the Mac_F manuscript and Sections 7 and 8 of
the note on NF. An abstract solution is the same thing as a model of the
finite basis for NF. A model of Mac and an abstract solution give a model of
Mac_F with the same pure theory as the given model of Mac.

Both inputs are used as given. No model is imported here from elsewhere.
-/

namespace ExactMac
open Set FirstOrder Language StrictHomogeneity StrictHomogeneity.WeakBoffa
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.BoundedBoffa BoffaF.FO Splitting

variable {M A : Type}

/-- Two matched copies of a solution, as points and as subsets of S. -/
theorem seven_of_incidence
    (N : FiveAxiomBasis.Basis A) (E : M → M → Prop) (S : M) (e₀ e₁ : A → M)
    (hex : Extensional N.mem) (hinj : Function.Injective e₀)
    (hs : ∀ z, E z S ↔ ∃ a, z = e₀ a)
    (hmem : ∀ z a, E z (e₁ a) ↔ ∃ b, N.mem b a ∧ z = e₀ b)
    (hall : ∀ y, FSubset E y S → ∃ a, y = e₁ a) :
    Seven E S (fun x y => ∃ a, x = e₀ a ∧ y = e₁ a) := by
  have inc : ∀ x a, E (e₀ x) (e₁ a) ↔ N.mem x a := by
    intro x a
    constructor
    · intro hx
      obtain ⟨b,hb,hxb⟩ := (hmem _ _).mp hx
      exact (hinj hxb).symm ▸ hb
    · intro hx
      exact (hmem _ _).mpr ⟨x,hx,rfl⟩
  have inj₁ : Function.Injective e₁ := by
    intro a b hab
    apply hex
    intro z
    exact (inc z a).symm.trans (by rw [hab]; exact inc z b)
  have pairs : ∀ x y r, FPair E (e₀ x) (e₀ y) (e₁ r) ↔
      ∀ z, N.mem z r ↔ z = x ∨ z = y := by
    intro x y r
    constructor
    · intro h z
      rw [← inc z r,h (e₀ z),hinj.eq_iff,hinj.eq_iff]
    · intro h z
      constructor
      · intro hz
        obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hz
        exact Or.imp (congrArg e₀) (congrArg e₀) ((h q).mp hq)
      · rintro (rfl | rfl)
        · exact (inc x r).mpr ((h x).mpr (Or.inl rfl))
        · exact (inc y r).mpr ((h y).mpr (Or.inr rfl))
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    constructor
    · rintro ⟨y,a,hx,_⟩
      exact (hs x).mpr ⟨a,hx⟩
    · intro hx
      obtain ⟨a,rfl⟩ := (hs _).mp hx
      exact ⟨e₁ a,a,rfl,rfl⟩
  · rintro x y ⟨a,rfl,rfl⟩ z hz
    obtain ⟨b,_,hb⟩ := (hmem _ _).mp hz
    exact (hs z).mpr ⟨b,hb⟩
  · rintro a b c d ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩
    exact ⟨fun h => congrArg e₁ (hinj h), fun h => congrArg e₀ (inj₁ h)⟩
  · intro y hy
    obtain ⟨a,hya⟩ := hall y hy
    exact ⟨e₀ a,a,rfl,hya⟩
  · intro a hsub
    obtain ⟨A',rfl⟩ := hall a hsub
    refine ⟨e₁ (N.sUnion A'),fun y => ?_⟩
    constructor
    · intro hy
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hy
      obtain ⟨k,hk,hqk⟩ := (N.mem_sUnion A' q).mp hq
      exact ⟨e₀ k,e₁ k,(inc _ _).mpr hk,⟨k,rfl,rfl⟩,(inc _ _).mpr hqk⟩
    · rintro ⟨x,z,hx,⟨k,rfl,rfl⟩,hy⟩
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hy
      exact (inc _ _).mpr ((N.mem_sUnion A' q).mpr ⟨k,(inc _ _).mp hx,hq⟩)
  · intro a b hsa hsb
    obtain ⟨R,rfl⟩ := hall a hsa
    obtain ⟨T,rfl⟩ := hall b hsb
    refine ⟨e₁ (N.ucomp R T),fun c => ?_⟩
    constructor
    · intro hc
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hc
      obtain ⟨x,y,z,r,s,hxz,hr,ht,hxy,hyz⟩ := (N.mem_ucomp R T q).mp hq
      exact ⟨e₀ r,e₀ s,e₁ r,e₁ s,e₁ q,(inc _ _).mpr hr,(inc _ _).mpr ht,
        ⟨r,rfl,rfl⟩,⟨s,rfl,rfl⟩,⟨q,rfl,rfl⟩,e₀ x,e₀ y,e₀ z,
        (pairs _ _ _).mpr hxy,(pairs _ _ _).mpr hyz,(pairs _ _ _).mpr hxz⟩
    · rintro ⟨a,b,u,v,w,hr,ht,⟨r,rfl,rfl⟩,⟨s,rfl,rfl⟩,
        ⟨q,rfl,rfl⟩,x,y,z,hxy,hyz,hxz⟩
      obtain ⟨i,_,rfl⟩ := (hmem x r).mp ((hxy x).mpr (Or.inl rfl))
      obtain ⟨j,_,rfl⟩ := (hmem y r).mp ((hxy y).mpr (Or.inr rfl))
      obtain ⟨k,_,rfl⟩ := (hmem z s).mp ((hyz z).mpr (Or.inr rfl))
      exact (inc _ _).mpr ((N.mem_ucomp R T q).mpr
        ⟨i,j,k,r,s,(pairs _ _ _).mp hxz,(inc _ _).mp hr,(inc _ _).mp ht,
          (pairs _ _ _).mp hxy,(pairs _ _ _).mp hyz⟩)
  · refine ⟨e₁ N.interRel,fun x => ?_⟩
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := (hmem _ _).mp hx
      obtain ⟨a,b,c,hpair,hca,hcb⟩ := (N.mem_interRel q).mp hq
      exact ⟨e₁ q,e₀ a,e₀ b,⟨q,rfl,rfl⟩,(pairs _ _ _).mpr hpair,
        e₁ a,e₁ b,⟨a,rfl,rfl⟩,⟨b,rfl,rfl⟩,e₀ c,
        (inc _ _).mpr hca,(inc _ _).mpr hcb⟩
    · rintro ⟨y,a,b,⟨q,rfl,rfl⟩,hpair,u,v,⟨i,rfl,rfl⟩,⟨j,rfl,rfl⟩,
        c,hca,hcb⟩
      obtain ⟨k,hki,rfl⟩ := (hmem _ _).mp hca
      exact (inc _ _).mpr ((N.mem_interRel q).mpr
        ⟨i,j,k,(pairs _ _ _).mp hpair,hki,(inc _ _).mp hcb⟩)

/-- Closure facts for the subsets of S. -/
structure Closed (E : M → M → Prop) (S : M) : Prop where
  ext : Extensional E
  finite : FiniteSets E
  cut : ∀ a b, ∃ c, Splitting.ext E c = Splitting.ext E S \ (Splitting.ext E a ∩ Splitting.ext E b)

def Point (E : M → M → Prop) (S : M) := {x : M // E x S}

def trace (E : M → M → Prop) (S a : M) : Set (Point E S) := {x | E x.1 a}

def family (E : M → M → Prop) (S : M) : Set (Set (Point E S)) :=
  {t | ∃ a, FSubset E a S ∧ trace E S a = t}

theorem trace_infinite {E : M → M → Prop} {S a : M} (h : FSubset E a S) :
    (trace E S a).Infinite ↔ (Splitting.ext E a).Infinite := by
  have e : Splitting.ext E a = Subtype.val '' trace E S a := by
    ext x; exact ⟨fun hx => ⟨⟨x, h x hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  rw [e, infinite_image_iff Subtype.val_injective.injOn]

theorem Closed.inter {E : M → M → Prop} {S : M} (h : Closed E S) {a : M} (ha : FSubset E a S)
    (b : M) : ∃ c, FSubset E c S ∧ Splitting.ext E c = Splitting.ext E a ∩ Splitting.ext E b := by
  obtain ⟨d, hd⟩ := h.cut a b
  obtain ⟨c, hc⟩ := h.cut d d
  have e : Splitting.ext E c = Splitting.ext E a ∩ Splitting.ext E b := by
    rw [hc, hd, inter_self, diff_diff_cancel_left]
    exact fun x hx => ha x hx.1
  exact ⟨c, fun x hx => by
    have : x ∈ Splitting.ext E c := hx
    rw [hc] at this; exact this.1, e⟩

/-- The subsets of S form an algebra of the kind compared in BackForth. -/
theorem Closed.algebra {E : M → M → Prop} {S : M} (h : Closed E S)
    (sp : ∀ a, (Splitting.ext E a).Infinite → ∃ c,
      (Splitting.ext E a ∩ Splitting.ext E c).Infinite ∧
      (Splitting.ext E a \ Splitting.ext E c).Infinite) :
    BackForth.Algebra (family E S) where
  univ := ⟨S, fun _ h => h, by ext x; exact ⟨fun _ => trivial, fun _ => x.2⟩⟩
  compl := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨c, hc⟩ := h.cut a a
    rw [inter_self] at hc
    have k : ∀ x, E x c ↔ E x S ∧ ¬ E x a := fun x => Set.ext_iff.mp hc x
    exact ⟨c, fun x hx => ((k x).mp hx).1, by
      ext x; exact (k x.1).trans (and_iff_right x.2)⟩
  inter := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, e⟩ := h.inter ha b
    exact ⟨c, hc, by ext x; exact Set.ext_iff.mp e x.1⟩
  single := by
    intro x
    obtain ⟨a, ha⟩ := h.finite {x.1} (finite_singleton _)
    have k : ∀ y, E y a ↔ y = x.1 := fun y => Set.ext_iff.mp ha y
    exact ⟨a, fun y hy => (k y).mp hy ▸ x.2, by
      ext y; exact (k y.1).trans Subtype.ext_iff.symm⟩
  split := by
    rintro _ ⟨a, ha, rfl⟩ hi
    obtain ⟨c, h1, h2⟩ := sp a ((trace_infinite ha).mp hi)
    obtain ⟨d, hd, e⟩ := h.inter ha c
    obtain ⟨q, hq⟩ := h.cut d d
    obtain ⟨g, hg, e'⟩ := h.inter ha q
    have k : ∀ x, E x d ↔ E x a ∧ E x c := fun x => Set.ext_iff.mp e x
    refine ⟨trace E S d, ⟨d, hd, rfl⟩, fun x hx => ((k x.1).mp hx).1, ?_, ?_⟩
    · rw [trace_infinite hd, e]; exact h1
    · have : trace E S a \ trace E S d = trace E S g := by
        ext x
        have h3 : E x.1 g ↔ E x.1 a ∧ E x.1 q := Set.ext_iff.mp e' x.1
        have h4 : E x.1 q ↔ E x.1 S ∧ ¬ (E x.1 d ∧ E x.1 d) := Set.ext_iff.mp hq x.1
        change (E x.1 a ∧ ¬ E x.1 d) ↔ E x.1 g
        rw [h3, h4]; have := x.2; tauto
      rw [this, trace_infinite hg]
      convert h2 using 1
      ext x
      have h3 : E x g ↔ E x a ∧ E x q := Set.ext_iff.mp e' x
      have h4 : E x q ↔ E x S ∧ ¬ (E x d ∧ E x d) := Set.ext_iff.mp hq x
      change E x g ↔ (E x a ∧ ¬ E x c)
      have := ha x; have := k x
      rw [h3, h4]; tauto

theorem family_countable [Countable M] (E : M → M → Prop) (S : M) : (family E S).Countable := by
  refine (countable_range (trace E S)).mono ?_
  rintro _ ⟨a, _, rfl⟩; exact mem_range_self a

theorem finiteSets_of {E : M → M → Prop} (h0 : ∃ a, ∀ x, ¬ E x a)
    (hi : ∀ a x, ∃ b, ∀ y, E y b ↔ y = x ∨ E y a) : FiniteSets E := by
  intro t ht
  induction t, ht using Set.Finite.induction_on with
  | empty => obtain ⟨a, ha⟩ := h0; exact ⟨a, by ext x; exact iff_of_false (ha x) (by simp)⟩
  | @insert x t _ _ ih =>
    obtain ⟨a, rfl⟩ := ih
    obtain ⟨b, hb⟩ := hi a x
    exact ⟨b, by ext y; exact hb y⟩

theorem mac_finite {E : M → M → Prop} (h : MacLane.BaseProperties E) : FiniteSets E := by
  refine finiteSets_of h.empty fun a x => ?_
  obtain ⟨p, hp⟩ := h.pair x x
  obtain ⟨q, hq⟩ := h.pair p a
  obtain ⟨u, hu⟩ := h.union q
  refine ⟨u, fun y => (hu y).trans ?_⟩
  constructor
  · rintro ⟨z, h1, h2⟩
    rcases (hq z).mp ‹_› with rfl | rfl
    · exact Or.inl (or_self_iff.mp ((hp y).mp ‹_›))
    · exact Or.inr ‹_›
  · rintro (e | e)
    · exact ⟨p, by first | exact ⟨(hq p).mpr (Or.inl rfl), (hp y).mpr (Or.inl e)⟩ | exact ⟨(hp y).mpr (Or.inl e), (hq p).mpr (Or.inl rfl)⟩⟩
    · exact ⟨a, by first | exact ⟨(hq a).mpr (Or.inr rfl), e⟩ | exact ⟨e, (hq a).mpr (Or.inr rfl)⟩⟩

theorem mac_closed {E : M → M → Prop} (h : MacLane.BaseProperties E) (S : M) : Closed E S where
  ext := h.ext
  finite := mac_finite h
  cut := by
    letI : Nonempty M := ⟨S⟩
    intro a b
    have hd : BDef E (fun v : Fin 1 → M => ¬ (E (v 0) a ∧ E (v 0) b)) :=
      bdef_not (bdef_and
        (bdef_mem (E := E) (n := 1) (.var 0) (.constant a))
        (bdef_mem (E := E) (n := 1) (.var 0) (.constant b)))
    obtain ⟨φ,hd,hφ⟩ := hd
    obtain ⟨c,hc⟩ := paramSeparation h.separation φ S hd
    exact ⟨c, by ext z; exact (hc z).trans (and_congr_right fun _ => hφ ![z])⟩

theorem basis_finite (N : FiveAxiomBasis.Basis A) : FiniteSets N.mem := by
  let co : A → A := fun a => N.stroke a a
  have hco : ∀ a y, N.mem y (co a) ↔ ¬ N.mem y a := fun a y => by
    simpa using N.mem_stroke a a y
  let full := N.stroke N.interRel (co N.interRel)
  have hf : ∀ y, N.mem y full := fun y => by
    refine (N.mem_stroke _ _ y).mpr ?_; rw [hco]; tauto
  refine finiteSets_of ⟨co full, fun x hx => (hco _ x).mp hx (hf x)⟩ fun a x => ?_
  refine ⟨N.stroke (co (N.singleton x)) (co a), fun y => ?_⟩
  rw [N.mem_stroke, hco, hco, N.mem_singleton]; tauto

theorem basis_closed (N : FiveAxiomBasis.Basis A) (he : Extensional N.mem) {V : A}
    (hV : ∀ x, N.mem x V) : Closed N.mem V where
  ext := he
  finite := basis_finite N
  cut := fun a b => ⟨N.stroke a b, by
    ext y; exact (N.mem_stroke a b y).trans ⟨fun h => ⟨hV y, h⟩, fun h => h.2⟩⟩

/-- Cantor's theorem gives infinitely many points. -/
theorem infinite_of_finiteSets {E : M → M → Prop} (h : FiniteSets E) : Infinite M := by
  by_contra hn
  haveI : Finite M := not_infinite_iff_finite.mp hn
  exact Function.cantor_surjective (Splitting.ext E) fun t => h t (toFinite t)

theorem nfAxiom_eval {R : A → A → Prop} (h : NFModel R) (σ : Fml Empty 0) (hs : NFAxiom σ) :
    σ.eval R Empty.elim Fin.elim0 := by
  cases hs with
  | ext => exact (eval_extensionality R).mpr h.extensionality
  | comp φ hφ => exact (eval_closeAll _).2 (fun w =>
        (eval_compOpen R φ w).2 (h.comprehension _ φ hφ w))

theorem nfModel_of_eval [Nonempty A] {R : A → A → Prop}
    (h : ∀ σ, NFAxiom σ → σ.eval R Empty.elim Fin.elim0) : NFModel R where
  nonempty := inferInstance
  extensionality := (eval_extensionality R).mp (h _ .ext)
  comprehension := fun _ φ hφ w =>
    (eval_compOpen R φ w).1 ((eval_closeAll _).1 (h _ (.comp φ hφ)) w)

theorem pure_translate {E : M → M → Prop} {S : M} {σ : Fml Empty 0}
    (h : σ.eval E Empty.elim Fin.elim0) : translate σ ∈ Splitting.Pure E S := by
  intro F
  letI := boffaStructure E S F
  exact (sent_translate (M := M) σ).mpr h

open BoffaF.Schema in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
/-- The finite basis on the same membership relation. -/
theorem five_of_nf {R : A → A → Prop} (H : NFModel R) : Five R := by
  classical
  have st (a b : A) : ∃ t, ∀ y, R y t ↔ ¬ (R y a ∧ R y b) := by
    obtain ⟨t,ht⟩ := H.comprehension 2 strokeF ⟨_,stroke_type⟩ ![a,b]
    exact ⟨t,fun y => (ht y).trans (by
      simp only [strokeF,Fml.eval_neg,Fml.eval_conj] <;> exact Iff.rfl)⟩
  have si (a : A) : ∃ t, ∀ y, R y t ↔ y = a :=
    H.comprehension 1 (.equal (.var 1) (.var 0)) ⟨fun _ => 0,rfl⟩ ![a]
  have un (a : A) : ∃ t, ∀ y, R y t ↔ ∃ z, R z a ∧ R y z := by
    obtain ⟨t,ht⟩ := H.comprehension 1 unionF ⟨_,union_type⟩ ![a]
    refine ⟨t,fun y => (ht y).trans ?_⟩
    simp only [unionF,Fml.eval_ex,Fml.eval_conj] <;> exact Iff.rfl
  have co (a b : A) : ∃ t, ∀ y, R y t ↔
      ∃ x z w r s, (∀ u, R u y ↔ u = x ∨ u = w) ∧ R r a ∧ R s b ∧
        (∀ u, R u r ↔ u = x ∨ u = z) ∧ (∀ u, R u s ↔ u = z ∨ u = w) := by
    obtain ⟨t,ht⟩ := H.comprehension 2 compF ⟨_,comp_type⟩ ![a,b]
    refine ⟨t,fun y => (ht y).trans ?_⟩
    simp only [compF,BoffaF.Schema.compBody,Fml.eval_ex,Fml.eval_conj,pair_eval] <;> exact Iff.rfl
  have ov : ∃ t, ∀ y, R y t ↔ ∃ a b c, (∀ u, R u y ↔ u = a ∨ u = b) ∧
      R c a ∧ R c b := by
    obtain ⟨t,ht⟩ := H.comprehension 0 overlapF ⟨_,overlap_type⟩ Fin.elim0
    refine ⟨t,fun y => (ht y).trans ?_⟩
    simp only [overlapF,BoffaF.Schema.overlapBody,Fml.eval_ex,Fml.eval_conj,pair_eval] <;> exact Iff.rfl
  exact ⟨H.extensionality, st, si, un, fun a d => by
    obtain ⟨t, ht⟩ := co a d
    refine ⟨t, fun y => (ht y).trans ?_⟩
    constructor
    · rintro ⟨x, z, w, r, s, h⟩; exact ⟨x, z, w, r, s, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
    · rintro ⟨x, z, w, r, s, h1, h2, h3, h4, h5⟩; exact ⟨x, z, w, r, s, h1, h2, h3, h4, h5⟩, ov⟩

/-- A countable version of the abstract solution in which infinite sets split. -/
theorem split_solution (h : BoffaF.HasNF) :
    ∃ (A : Type) (N : FiveAxiomBasis.Basis A) (V : A), Countable A ∧ Infinite A ∧
      Extensional N.mem ∧ (∀ x, N.mem x V) ∧
      BackForth.Algebra (family N.mem V) := by
  obtain ⟨A, N, he⟩ := h
  let Q : BoffaF.NF := ⟨A, N, he⟩
  have hQ : NFModel N.mem := Q.full
  letI : Nonempty A := hQ.nonempty
  obtain ⟨V, hV⟩ : ∃ V, ∀ x, N.mem x V := by
    obtain ⟨a, ha⟩ := basis_finite N ∅ finite_empty
    exact ⟨N.stroke a a, fun x => (N.mem_stroke a a x).mpr fun hx => by
      have : x ∈ Splitting.ext N.mem a := hx.1
      rw [ha] at this; exact this⟩
  obtain ⟨D, iD, cD, hD, sp⟩ := Splitting.extension N.mem V (basis_finite N)
  have hall : ∀ x : D, elem true D x (points D) := by
    have : D ⊨ (.all (mem (v 0) s) : P true 0) := hD _ fun F => by
      letI := boffaStructure N.mem V F
      refine (sent_eval _).mpr ?_
      rw [sat_all]; intro x; rw [sat_mem, val_s, val_v]; exact hV x
    have := (sent_eval _).mp this
    rw [sat_all] at this
    intro x
    have := this x
    rw [sat_mem, val_s, val_v] at this; exact this
  letI : Nonempty D := ⟨points D⟩
  have hR : NFModel (elem true D) := nfModel_of_eval fun σ hσ =>
    (sent_translate (M := D) σ).mp (hD _ (pure_translate (nfAxiom_eval hQ σ hσ)))
  have five : Five (elem true D) := by
    exact five_of_nf hR
  let N' := makeBasis (elem true D) five
  have he' : Extensional N'.mem := five.1
  exact ⟨D, N', points D, cD, infinite_of_finiteSets (basis_finite N'), he', hall,
    (basis_closed N' he' hall).algebra sp⟩

/-- The common step of both consistency directions. -/
theorem transfer (hN : BoffaF.HasNF) {E : M → M → Prop} (hb : MacLane.BaseProperties E)
    {S : M} (hS : (Splitting.ext E S).Infinite) :
    ∃ (D : Type) (E' : D → D → Prop) (S' : D) (F : D → D → Prop),
      (∀ σ : Fml Empty 0, σ.eval E Empty.elim Fin.elim0 ↔ σ.eval E' Empty.elim Fin.elim0) ∧
      MacLane.BaseProperties E' ∧ Seven E' S' F := by
  obtain ⟨A, N, V, cA, iA, he, hV, aA⟩ := split_solution hN
  obtain ⟨D, iD, cD, hD, sp⟩ := Splitting.extension E S (mac_finite hb)
  have pure : ∀ σ : Fml Empty 0,
      σ.eval E Empty.elim Fin.elim0 → σ.eval (elem true D) Empty.elim Fin.elim0 := fun σ h =>
    (sent_translate (M := D) σ).mp (hD _ (pure_translate h))
  have hb' : MacLane.BaseProperties (elem true D) := (MacLane.eval_base _).mp fun φ hφ =>
    pure φ ((MacLane.eval_base E).mpr hb φ hφ)
  have hS' : (Splitting.ext (elem true D) (points D)).Infinite := infinite_iff.mpr fun n =>
    (many_eval n).mp (hD _ fun F => by
      letI := boffaStructure E S F
      exact (many_eval n).mpr (infinite_iff.mp hS n))
  let P1 := Point N.mem V
  let P2 := Point (elem true D) (points D)
  haveI : Countable P1 := Subtype.countable
  haveI i1 : Infinite P1 := Infinite.of_injective (fun x : A => (⟨x, hV x⟩ : P1))
    fun x y h => congrArg Subtype.val h
  haveI i2 : Infinite P2 := hS'.to_subtype
  obtain ⟨u, w, hu⟩ := BackForth.iso aA ((mac_closed hb' (points D)).algebra sp)
    (family_countable _ _) (family_countable _ _)
  let B : A → family N.mem V := fun a => ⟨trace N.mem V a, a, fun x _ => hV x, rfl⟩
  have pick : ∀ a : A, ∃ d, FSubset (elem true D) d (points D) ∧
      trace (elem true D) (points D) d = (w (B a)).1 := fun a => (w (B a)).2
  choose e₁ h1 h2 using pick
  let e₀ : A → D := fun a => (u ⟨a, hV a⟩).1
  have inc : ∀ (z : P2) a, elem true D z.1 (e₁ a) ↔ N.mem (u.symm z).1 a := by
    intro z a
    have := hu (u.symm z) (B a)
    rw [u.apply_symm_apply, ← h2 a] at this
    exact this.symm
  refine ⟨D, elem true D, points D, _, fun σ => ⟨pure σ, fun h => ?_⟩, hb',
    seven_of_incidence N (elem true D) (points D) e₀ e₁ he ?_ ?_ ?_ ?_⟩
  · by_contra hn
    exact pure (.imp σ .bot) hn h
  · intro a b h
    exact congrArg Subtype.val (u.injective (Subtype.ext h))
  · intro z
    constructor
    · intro hz
      exact ⟨(u.symm ⟨z, hz⟩).1, by simp [e₀]⟩
    · rintro ⟨a, rfl⟩; exact (u ⟨a, hV a⟩).2
  · intro z a
    constructor
    · intro hz
      have hz' := h1 a z hz
      exact ⟨(u.symm ⟨z, hz'⟩).1, (inc ⟨z, hz'⟩ a).mp hz, by simp [e₀]⟩
    · rintro ⟨b, hb, rfl⟩
      exact (inc (u ⟨b, hV b⟩) a).mpr (by simpa using hb)
  · intro y hy
    let t : family (elem true D) (points D) := ⟨trace _ _ y, y, hy, rfl⟩
    obtain ⟨a, ha, ht⟩ := (w.symm t).2
    refine ⟨a, hb'.ext _ _ fun z => ?_⟩
    have e : w (B a) = t := by
      rw [← w.apply_symm_apply t]; exact congrArg w (Subtype.ext ht)
    have h3 : trace (elem true D) (points D) (e₁ a) = trace _ _ y := by rw [h2, e]
    constructor
    · intro hz; exact (Set.ext_iff.mp h3 ⟨z, hy z hz⟩).mpr hz
    · intro hz; exact (Set.ext_iff.mp h3 ⟨z, h1 a z hz⟩).mp hz

/-- An inductive set has infinitely many members. -/
theorem mac_infinite {E : M → M → Prop} (hb : MacLane.BaseProperties E) :
    ∃ S, (Splitting.ext E S).Infinite := by
  obtain ⟨S, ⟨e, _, he⟩, hs⟩ := hb.infinity
  choose! f hf hf' using hs
  let x : ℕ → M := fun n => Nat.rec e (fun _ y => f y) n
  have hx : ∀ n, E (x n) S := fun n => by
    induction n with
    | zero => exact he
    | succ n ih => exact hf _ ih
  have hlt : ∀ m n, m < n → E (x m) (x n) := by
    intro m n h
    induction n with
    | zero => omega
    | succ n ih =>
      refine (hf' _ (hx n) _).mpr ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact Or.inl (ih h)
      · exact Or.inr rfl
  have irr : ∀ y, ¬ E y y := by
    intro y hy
    obtain ⟨p, hp⟩ := hb.pair y y
    obtain ⟨z, hz, h⟩ := hb.foundation p ⟨y, (hp y).mpr (Or.inl rfl)⟩
    have : z = y := or_self_iff.mp ((hp z).mp hz)
    subst this; exact h z hy hz
  refine ⟨S, infinite_of_injective_forall_mem (f := x) ?_ hx⟩
  intro m n h
  rcases lt_trichotomy m n with k | k | k
  · exact absurd (h ▸ hlt m n k) (irr _)
  · exact k
  · exact absurd (h ▸ hlt n m k) (irr _)

/-- Both hypotheses are used through their models. -/
theorem macF_of_mac_of_nf (h : Ground.Consistent Mac)
    (hN : Ground.Consistent WeakBoffa.NFTheory) : Ground.Consistent MacF := by
  obtain ⟨M, E, _, hb⟩ := mac_iff.mp h
  obtain ⟨S, hS⟩ := mac_infinite hb
  obtain ⟨D, E', S', F, _, hb', hF⟩ := transfer (BoffaF.original_iff.mp hN) hb hS
  exact macF_iff.mpr ⟨D, E', S', F, hb', hF⟩

theorem macF_iff_mac_and_nf : Ground.Consistent MacF ↔
    Ground.Consistent Mac ∧ Ground.Consistent WeakBoffa.NFTheory :=
  ⟨fun h => ⟨mac_of_macF h, nf_of_macF h⟩, fun h => macF_of_mac_of_nf h.1 h.2⟩

end ExactMac
