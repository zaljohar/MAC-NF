import BoffaF.Stratified

/-!
Boffa, Proposition 3. Two representatives are identified if their images
agree at some common higher level. The membership relation is given by
the fibres of representatives one level up.
-/

namespace BoffaF.NF
open FiveAxiomBasis StrictHomogeneity
open StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
variable (M : NF)

/-- Raise from level i to level k. For k ≤ i this is the identity. -/
noncomputable def push (i : ℕ) : ℕ → M.A → M.A
  | 0, x => x
  | k+1, x => if i ≤ k then M.up k (push i k x) else x

theorem push_start {i k : ℕ} (h : k ≤ i) (x : M.A) : M.push i k x = x := by
  cases k with
  | zero => rfl
  | succ k => rw [push, if_neg (by omega)]

theorem push_next {i k : ℕ} (h : i ≤ k) (x : M.A) :
    M.push i (k+1) x = M.up k (M.push i k x) := by
  rw [push, if_pos h]

theorem push_inj (i k : ℕ) : Function.Injective (M.push i k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
      intro x y h
      by_cases hi : i ≤ k
      · rw [M.push_next hi, M.push_next hi] at h
        exact ih (M.up_inj k h)
      · rw [M.push_start (show k+1 ≤ i by omega) x,
          M.push_start (show k+1 ≤ i by omega) y] at h
        exact h

theorem push_comp {i k l : ℕ} (h : i ≤ k) (g : k ≤ l) (x : M.A) :
    M.push k l (M.push i k x) = M.push i l x := by
  induction l, g using Nat.le_induction with
  | base => exact M.push_start le_rfl _
  | succ l hl ih =>
      rw [M.push_next hl, M.push_next (h.trans hl), ih]

theorem push_graph {i k : ℕ} (h : i ≤ k) :
    M.Rel i k (fun x y => M.push i k x = y) := by
  induction k, h using Nat.le_induction with
  | base =>
      exact (Rel.same (M := M) i).congr (fun x y => by rw [M.push_start le_rfl])
  | succ k hk ih =>
      apply (ih.comp (M.up_graph k)).congr
      intro x y
      rw [M.push_next hk]
      constructor
      · rintro ⟨z,rfl,e⟩
        exact e
      · exact fun e => ⟨_, rfl, e⟩

def Meet (a b : ℕ × M.A) : Prop :=
  ∃ k, a.1 ≤ k ∧ b.1 ≤ k ∧ M.push a.1 k a.2 = M.push b.1 k b.2

theorem meet_later {a b : ℕ × M.A} {k l : ℕ} (ha : a.1 ≤ k) (hb : b.1 ≤ k)
    (eq : M.push a.1 k a.2 = M.push b.1 k b.2) (h : k ≤ l) :
    M.push a.1 l a.2 = M.push b.1 l b.2 := by
  rw [← M.push_comp ha h, ← M.push_comp hb h, eq]

def system : Setoid (ℕ × M.A) where
  r := M.Meet
  iseqv := by
    refine ⟨fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩, ?_, ?_⟩
    · rintro a b ⟨k,ha,hb,e⟩
      exact ⟨k,hb,ha,e.symm⟩
    · rintro a b c ⟨k,ha,hb,e⟩ ⟨l,hb',hc,f⟩
      exact ⟨max k l, ha.trans (le_max_left _ _), hc.trans (le_max_right _ _),
        (M.meet_later (a := a) (b := b) ha hb e (le_max_left k l)).trans
          (M.meet_later (a := b) (b := c) hb' hc f (le_max_right k l))⟩

def Obj := Quotient M.system

def emb (n : ℕ) (x : M.A) : M.Obj := Quotient.mk M.system (n,x)

theorem covers (a : M.Obj) : ∃ n x, a = M.emb n x := by
  unfold Obj at a
  refine Quotient.inductionOn a ?_
  rintro ⟨n,x⟩
  exact ⟨n,x,rfl⟩

theorem emb_inj (n : ℕ) : Function.Injective (M.emb n) := by
  intro x y h
  change Quotient.mk M.system (n,x) = Quotient.mk M.system (n,y) at h
  have he : M.Meet (n,x) (n,y) := Quotient.exact h
  obtain ⟨k,_,_,e⟩ := he
  exact M.push_inj n k e

theorem emb_push {i k : ℕ} (h : i ≤ k) (x : M.A) :
    M.emb k (M.push i k x) = M.emb i x := by
  unfold emb
  apply Quotient.sound
  exact ⟨k,le_rfl,h,M.push_start le_rfl _⟩

theorem emb_up (i : ℕ) (x : M.A) : M.emb (i+1) (M.up i x) = M.emb i x := by
  have e := M.emb_push (Nat.le_succ i) x
  rwa [M.push_next le_rfl, M.push_start le_rfl] at e

theorem cover_above (a : M.Obj) (i : ℕ) : ∃ k x, i ≤ k ∧ a = M.emb k x := by
  obtain ⟨n,x,rfl⟩ := M.covers a
  exact ⟨max n i, _, le_max_right _ _, (M.emb_push (le_max_left n i) x).symm⟩

theorem two_above (a b : M.Obj) (i : ℕ) :
    ∃ k x y, i ≤ k ∧ a = M.emb k x ∧ b = M.emb k y := by
  obtain ⟨n,x,hn,rfl⟩ := M.cover_above a i
  obtain ⟨k,y,hk,rfl⟩ := M.cover_above b n
  exact ⟨k, _, y, hn.trans hk, (M.emb_push hk x).symm, rfl⟩

def Fibre (n : ℕ) (y : M.A) (a : M.Obj) : Prop :=
  ∃ x, M.N.mem x y ∧ a = M.emb n x

theorem fibre_up (n : ℕ) (y : M.A) (a : M.Obj) :
    M.Fibre (n+1) (M.up (n+1) y) a ↔ M.Fibre n y a := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨x,hx,rfl⟩ := (M.mem_up n y z).mp hz
    exact ⟨x,hx,M.emb_up n x⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨M.up n x, (M.mem_up _ _ _).mpr ⟨x,hx,rfl⟩, (M.emb_up n x).symm⟩

theorem fibre_push {n k : ℕ} (h : n ≤ k) (y : M.A) (a : M.Obj) :
    M.Fibre k (M.push (n+1) (k+1) y) a ↔ M.Fibre n y a := by
  induction k, h using Nat.le_induction with
  | base => rw [M.push_start le_rfl]
  | succ k hk ih =>
      rw [M.push_next (Nat.succ_le_succ hk), M.fibre_up, ih]

def E (a b : M.Obj) : Prop :=
  ∃ n y, b = M.emb (n+1) y ∧ M.Fibre n y a

theorem members (n : ℕ) (y : M.A) (a : M.Obj) :
    M.E a (M.emb (n+1) y) ↔ ∃ x, M.N.mem x y ∧ a = M.emb n x := by
  constructor
  · rintro ⟨m,z,eq,hz⟩
    let k := max n m
    have hn : n ≤ k := le_max_left _ _
    have hm : m ≤ k := le_max_right _ _
    have e : M.push (n+1) (k+1) y = M.push (m+1) (k+1) z := by
      apply M.emb_inj (k+1)
      rw [M.emb_push (Nat.succ_le_succ hn), M.emb_push (Nat.succ_le_succ hm), eq]
    apply (M.fibre_push hn y a).mp
    rw [e]
    exact (M.fibre_push hm z a).mpr hz
  · exact fun h => ⟨n,y,rfl,h⟩

theorem adjacent (n : ℕ) (x y : M.A) :
    M.E (M.emb n x) (M.emb (n+1) y) ↔ M.N.mem x y := by
  rw [M.members]
  constructor
  · rintro ⟨z,hz,e⟩
    rw [M.emb_inj n e]
    exact hz
  · exact fun h => ⟨x,h,rfl⟩

theorem transitive_level (n : ℕ) (y : M.A) (a : M.Obj) (h : M.E a (M.emb n y)) :
    ∃ x, a = M.emb n x := by
  rw [← M.emb_up n y, M.members] at h
  obtain ⟨x,_,e⟩ := h
  exact ⟨x,e⟩

theorem rel_mem_le {i k : ℕ} (hi : i ≤ k) {j : ℕ} (hj : j ≤ k+1) :
    M.Rel i j (fun x y => M.E (M.emb i x) (M.emb j y)) := by
  have left := M.push_graph hi
  have right := M.push_graph hj
  apply ((left.comp (Rel.member k)).comp right.flip).congr
  intro x y
  rw [← M.emb_push hi x, ← M.emb_push hj y, M.adjacent]
  constructor
  · rintro ⟨w,⟨z,ez,hz⟩,ew⟩
    subst w
    subst z
    exact hz
  · exact fun h => ⟨_,⟨_,rfl,h⟩,rfl⟩

theorem rel_mem (i j : ℕ) :
    M.Rel i j (fun x y => M.E (M.emb i x) (M.emb j y)) :=
  M.rel_mem_le (le_max_left i j) ((le_max_right i j).trans (Nat.le_succ _))

theorem restrict (n : ℕ) (a : M.Obj) :
    ∃ t, ∀ x, M.N.mem x t ↔ M.E (M.emb n x) a := by
  obtain ⟨m,y,rfl⟩ := M.covers a
  exact (M.rel_mem n m).flip.fiber y

theorem extensional : Extensional M.E := by
  intro a b hab
  obtain ⟨k,x,y,hk,rfl,rfl⟩ := M.two_above a b 1
  cases k with
  | zero => omega
  | succ n =>
      apply congrArg (M.emb (n+1))
      exact M.ext x y (fun z => (M.adjacent _ z x).symm.trans
        ((hab (M.emb n z)).trans (M.adjacent _ z y)))

/-- Every internal subset of one level already occurs at its successor. -/
theorem lower (n : ℕ) (a : M.Obj) (h : ∀ z, M.E z a → ∃ x, z = M.emb n x) :
    ∃ t, a = M.emb (n+1) t := by
  obtain ⟨t,ht⟩ := M.restrict n a
  refine ⟨t, M.extensional _ _ ?_⟩
  intro z
  rw [M.members]
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := h z hz
    exact ⟨x,(ht x).mpr hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (ht x).mp hx

theorem pairing : HasPairs M.E := by
  intro a b
  obtain ⟨n,x,y,_,rfl,rfl⟩ := M.two_above a b 0
  refine ⟨M.emb (n+1) (UPair M.N x y), fun z => ?_⟩
  rw [M.members]
  constructor
  · rintro ⟨u,hu,rfl⟩
    rcases (mem_upair M.N x y u).mp hu with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨x,(mem_upair _ _ _ _).mpr (Or.inl rfl),rfl⟩
    · exact ⟨y,(mem_upair _ _ _ _).mpr (Or.inr rfl),rfl⟩

theorem unions : HasUnions M.E := by
  intro a
  obtain ⟨k,t,hk,rfl⟩ := M.cover_above a 2
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  refine ⟨M.emb (n+1) (M.N.sUnion t), fun z => ?_⟩
  rw [M.members]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,hy,h⟩ := (M.N.mem_sUnion t x).mp hx
    exact ⟨M.emb (n+1) y, (M.adjacent _ _ _).mpr hy, (M.adjacent _ _ _).mpr h⟩
  · rintro ⟨w,hw,hz⟩
    obtain ⟨y,hy,rfl⟩ := (M.members _ _ _).mp hw
    obtain ⟨x,hx,rfl⟩ := (M.members _ _ _).mp hz
    exact ⟨x, (M.N.mem_sUnion _ _).mpr ⟨y,hy,hx⟩, rfl⟩

theorem powers : HasPowerSets M.E := by
  intro a
  obtain ⟨k,t,hk,rfl⟩ := M.cover_above a 1
  cases k with
  | zero => omega
  | succ n =>
      refine ⟨M.emb (n+2) (Power M.N t), fun z => ?_⟩
      rw [M.members]
      constructor
      · rintro ⟨x,hx,rfl⟩ u hu
        obtain ⟨v,hv,rfl⟩ := (M.members n x u).mp hu
        exact (M.adjacent n v t).mpr ((mem_power M.N t x).mp hx v hv)
      · intro h
        obtain ⟨x,rfl⟩ := M.lower n z (by
          intro u hu
          obtain ⟨v,_,ev⟩ := (M.members n t u).mp (h u hu)
          exact ⟨v,ev⟩)
        refine ⟨x,(mem_power M.N t x).mpr ?_,rfl⟩
        exact fun v hv => (M.adjacent n v t).mp (h _ ((M.adjacent n v x).mpr hv))

def S : M.Obj := M.emb 1 (Univ M.N)

theorem at_zero (z : M.Obj) : M.E z M.S ↔ ∃ a, z = M.emb 0 a := by
  unfold S
  rw [M.members 0]
  constructor
  · rintro ⟨a,_,e⟩
    exact ⟨a,e⟩
  · rintro ⟨a,e⟩
    exact ⟨a,mem_univ M.N a,e⟩

theorem self_mem (n : ℕ) (x : M.A) (h : M.E (M.emb n x) (M.emb n x)) :
    ∃ y, M.emb n x = M.emb 0 y := by
  induction n generalizing x with
  | zero => exact ⟨x,rfl⟩
  | succ n ih =>
      have hx : M.N.mem x (M.up (n+1) x) :=
        (M.adjacent _ _ _).mp (by rwa [M.emb_up])
      obtain ⟨z,_,e⟩ := (M.mem_up n x x).mp hx
      have ez : M.emb (n+1) x = M.emb n z := by rw [← e, M.emb_up]
      rw [ez] at h
      obtain ⟨y,hy⟩ := ih z h
      exact ⟨y,ez.trans hy⟩

theorem quine (a : M.Obj) : M.E a M.S ↔ ∀ z, M.E z a ↔ z = a := by
  rw [M.at_zero]
  constructor
  · rintro ⟨x,rfl⟩ z
    have e := M.members 0 (M.up 0 x) z
    rw [M.emb_up, M.up_zero] at e
    rw [e]
    constructor
    · rintro ⟨y,hy,ez⟩
      exact ez.trans (congrArg (M.emb 0) ((M.N.mem_singleton x y).mp hy))
    · exact fun hz => ⟨x,(M.N.mem_singleton x x).mpr rfl,hz⟩
  · intro h
    obtain ⟨n,x,rfl⟩ := M.covers a
    exact M.self_mem n x ((h _).mpr rfl)

end BoffaF.NF
