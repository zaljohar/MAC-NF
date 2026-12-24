import PAProof.Levels

/-! # The union of the levels -/

namespace PAProof.Up
open ExactMac PAProof StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
  StrictHomogeneity.CoherentTagged StrictHomogeneity.DefinableMaps
open StrictHomogeneity (HasPowerSets IsPowerSet)
variable [G : PAProof.Gnd] [W : Typed.Gnd] [cU : Cd Typed.U] [dE : DE]

theorem dT : Dp fun p : N × U => E p.2 (A p.1) := by pdf
def T : Type := {p : N × U // E p.2 (A p.1)}
noncomputable instance : Cd T := Cd.sub dT
def tv (p : T) : N × U := p.1
theorem Df.tv0 : Df (tv : T → N × U) := Df.val1 dT
@[pdf] theorem Df.tv' {X : Type} [Cd X] {f : X → T} (h : Df f) : Df fun x => tv (f x) := Df.tv0.comp h

instance rel : Setoid T where
  r p q := ∃ n m, p.1.1 + n = q.1.1 + m ∧ rs p.1.1 p.1.2 n = rs q.1.1 q.1.2 m
  iseqv := by
    refine ⟨fun a => ⟨0, 0, rfl, rfl⟩, fun ⟨n, m, h, k⟩ => ⟨m, n, h.symm, k.symm⟩, ?_⟩
    rintro p q r ⟨n, m, h, k⟩ ⟨n', m', h', k'⟩
    refine ⟨n + n', m' + m, ?_, ?_⟩
    · calc p.1.1 + (n + n') = (p.1.1 + n) + n' := by ring
        _ = (q.1.1 + n') + m := by rw [h]; ring
        _ = _ := by rw [h']; ring
    · rw [← rs_add, h, k, rs_add, add_comm m n', ← rs_add, h', k', rs_add]
theorem dRl : Dp fun p : T × T => p.1 ≈ p.2 := by
  exact Dp.congr (P := fun p : T × T => ∃ n m, (tv p.1).1 + n = (tv p.2).1 + m ∧
    rs (tv p.1).1 (tv p.1).2 n = rs (tv p.2).1 (tv p.2).2 m) (by pdf) fun _ => Iff.rfl
/-- The limit. -/
def L : Type := Quotient (rel (G := G))
noncomputable instance : Cd L := Cd.quot rel dRl
def mkL (t : T) : L := Quotient.mk rel t
@[pdf] theorem Df.mkL' {X : Type} [Cd X] {f : X → T} (h : Df f) : Df fun x => mkL (f x) :=
  Df.comp (g := mkL) (Df.quot rel dRl) h
theorem n_in (u : Typed.N) : E (Typed.Int.el u) (A 0) := A_z.mpr ⟨u, rfl⟩
noncomputable def t0 : T := ⟨(0, _), n_in Typed.zero⟩
/-- The element given by x at level i. -/
noncomputable def j (i : N) (x : U) : L := by
  classical exact if h : E x (A i) then mkL ⟨(i, x), h⟩ else mkL t0
theorem j_mk {i : N} {x : U} (h : E x (A i)) : j i x = mkL ⟨(i, x), h⟩ := by unfold j; rw [dif_pos h]
theorem j_not {i : N} {x : U} (h : ¬ E x (A i)) : j i x = mkL t0 := by unfold j; rw [dif_neg h]
theorem Df.j0 : Df fun p : N × U => j p.1 p.2 := by
  refine Df.of_graph (R := fun (p : N × U) (a : L) => (∃ t : T, tv t = p ∧ mkL t = a) ∨
    (¬ E p.2 (A p.1) ∧ a = mkL t0)) (by pdf) fun p a => ?_
  by_cases h : E p.2 (A p.1)
  · rw [j_mk h]
    constructor
    · exact fun e => .inl ⟨⟨p, h⟩, rfl, e⟩
    · rintro (⟨t, rfl, e⟩ | ⟨k, _⟩)
      · exact e
      · exact (k h).elim
  · rw [j_not h]
    constructor
    · exact fun e => .inr ⟨h, e.symm⟩
    · rintro (⟨t, rfl, e⟩ | ⟨_, e⟩)
      · exact (h t.2).elim
      · exact e.symm
@[pdf] theorem Df.j' {X : Type} [Cd X] {f : X → N} {g : X → U} (h : Df f) (k : Df g) : Df fun x => j (f x) (g x) :=
  Df.comp2 (R := j) Df.j0 h k
theorem j_eq {i k : N} {x y : U} (h : E x (A i)) (h' : E y (A k)) :
    j i x = j k y ↔ ∃ n m, i + n = k + m ∧ rs i x n = rs k y m := by
  rw [j_mk h, j_mk h']; exact Quotient.eq (r := rel)
theorem j_rs {i : N} {x : U} (h : E x (A i)) (n : N) : j (i+n) (rs i x n) = j i x :=
  (j_eq (rs_in h n) h).mpr ⟨0, n, by rw [add_zero], by rw [rs_z]⟩
theorem j_e {i : N} {x : U} (h : E x (A i)) : j (i+1) (e i x) = j i x := by rw [← rs_1]; exact j_rs h 1
theorem j_inj {i : N} {x y : U} (hx : E x (A i)) (hy : E y (A i)) (h : j i x = j i y) : x = y := by
  obtain ⟨n, m, h1, h2⟩ := (j_eq hx hy).mp h
  obtain rfl := add_left_cancel h1; exact rs_inj hx hy h2
theorem j_cases (a : L) : ∃ i x, E x (A i) ∧ a = j i x := by
  obtain ⟨⟨⟨i, x⟩, h⟩, rfl⟩ := Quotient.exists_rep a; exact ⟨i, x, h, (j_mk h).symm⟩
theorem j_high (a : L) : ∃ i, ∀ k, i ≤ k → ∃ x, E x (A k) ∧ a = j k x := by
  obtain ⟨i, x, h, rfl⟩ := j_cases a
  exact ⟨i, fun k l => by obtain ⟨n, rfl⟩ := le_def.mp l; exact ⟨_, rs_in h n, (j_rs h n).symm⟩⟩
theorem sub_el {i : N} {B x : U} (hB : E B (A (i+1))) (h : E x B) : E x (A i) := A_S.mp hB x h

def Me (a b : L) : Prop := ∃ i B x, E B (A (i+1)) ∧ b = j (i+1) B ∧ E x B ∧ a = j i x
@[pdf] theorem Dp.Me' {X : Type} [Cd X] {f g : X → L} (h : Df f) (k : Df g) : Dp fun x => Me (f x) (g x) := by
  unfold Me; pdf
theorem ext_step {i : N} {B : U} (hB : E B (A (i+1))) (n : N) (a : L) :
    (∃ x, E x (rs (i+1) B n) ∧ a = j (i+n) x) ↔ ∃ x, E x B ∧ a = j i x := by
  refine ind (P := fun n => (∃ x, E x (rs (i+1) B n) ∧ a = j (i+n) x) ↔ ∃ x, E x B ∧ a = j i x) (by pdf)
    (by rw [rs_z, add_zero]) (fun n ih => ?_) n
  have q : i + 1 + n = i + n + 1 := by ring
  have h := rs_in hB n
  rw [q] at h
  rw [← ih, rs_S, q]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (e_S h).mp hy
    exact ⟨x, hx, by rw [← add_assoc]; exact j_e (sub_el h hx)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, (e_S h).mpr ⟨x, hx, rfl⟩, by rw [← add_assoc]; exact (j_e (sub_el h hx)).symm⟩
theorem me_set {i : N} {B : U} (hB : E B (A (i+1))) (a : L) : Me a (j (i+1) B) ↔ ∃ x, E x B ∧ a = j i x := by
  constructor
  · rintro ⟨k, C, x, hC, q, hx, rfl⟩
    have e1 : i + 1 + k = k + 1 + i := by ring
    have : rs (i+1) B k = rs (k+1) C i := by
      refine j_inj (rs_in hB k) (e1 ▸ rs_in hC i) ?_
      have := j_rs hC i; rw [← e1] at this
      rw [j_rs hB, this, q]
    rw [← ext_step hB k, this, add_comm i k, ext_step hC]; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨i, B, x, hB, rfl, hx, rfl⟩
theorem me_el {i : N} {x B : U} (hB : E B (A (i+1))) (hx : E x (A i)) : Me (j i x) (j (i+1) B) ↔ E x B :=
  (me_set hB _).trans ⟨fun ⟨_, h, q⟩ => j_inj hx (sub_el hB h) q ▸ h, fun h => ⟨x, h, rfl⟩⟩
theorem me_same {i : N} {x : U} (h : E x (A i)) (a : L) : Me a (j i x) ↔ ∃ y, E y (e i x) ∧ a = j i y := by
  rw [← j_e h]; exact me_set (e_in _ _) _
theorem me_pt {i : N} {x y : U} (hx : E x (A i)) (hy : E y (A i)) : Me (j i x) (j i y) ↔ Rel (Q i) x y := by
  rw [← j_e hy, me_el (e_in _ _) hx, mem_e, and_iff_right hx]
theorem me_n (u v : Typed.N) : Me (j 0 (Typed.Int.el u)) (j 0 (Typed.Int.el v)) ↔ Typed.bits v u :=
  (me_pt (n_in u) (n_in v)).trans (Q_z u v)
theorem me_n' (v : Typed.N) (a : L) : Me a (j 0 (Typed.Int.el v)) ↔ ∃ u : Typed.N, Typed.bits v u ∧ a = j 0 (Typed.Int.el u) := by
  rw [me_same (n_in v)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨h, k⟩ := mem_e.mp hy
    obtain ⟨u, rfl⟩ := A_z.mp h; exact ⟨u, (Q_z u v).mp k, rfl⟩
  · rintro ⟨u, h, rfl⟩; exact ⟨_, mem_e.mpr ⟨n_in u, (Q_z u v).mpr h⟩, rfl⟩

/-- The part of any element inside one level is a set. -/
theorem trace0 (n : N) : ∀ i B, E B (A (i+n+1)) → ∃ t, E t (A (i+1)) ∧ ∀ x, E x (A i) → (E x t ↔ E (rs i x n) B) := by
  refine ind (P := fun n => ∀ i B, E B (A (i+n+1)) → ∃ t, E t (A (i+1)) ∧ ∀ x, E x (A i) → (E x t ↔ E (rs i x n) B))
    (by pdf) ?_ ?_ n
  · intro i B h; rw [add_zero] at h; exact ⟨B, h, fun x _ => by rw [rs_z]⟩
  · intro n ih i B h
    obtain ⟨t', _, h2⟩ := ih (i+1) B (by rwa [show i + (n+1) + 1 = i + 1 + n + 1 by ring] at h)
    let S : Typed.Pow (Typed.Pow (El (A i))) := ⟨fun s => E (Typed.code s) t', t', fun _ => Iff.rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : El (A i) → El (A i) → Prop, R = fun x y => Rel (Q i) x.1 y.1 := ⟨_, rfl⟩
    have dR : Typed.Dp fun p : El (A i) × El (A i) => R p.1 p.2 := by rw [hR]; exact dRel _ _
    have d : Typed.Dp fun x : El (A i) => ∃ s, S s ∧ ∀ z, s z ↔ R z x := by dt
    obtain ⟨t, k1, k2⟩ := col d
    refine ⟨t, A_S.mpr k1, fun x hx => (k2 ⟨x, hx⟩).trans ?_⟩
    rw [rs_S', ← h2 _ (e_in i x)]
    have c : ∀ s : Typed.Pow (El (A i)), (∀ z, s z ↔ R z ⟨x, hx⟩) ↔ Typed.code s = e i x := by
      intro s; subst hR
      constructor
      · intro h; refine uext fun z => (Typed.code_mem s z).trans (Iff.trans ?_ mem_e.symm)
        exact ⟨fun ⟨a, q, k⟩ => q ▸ ⟨a.2, (h a).mp k⟩, fun k => ⟨⟨z, k.1⟩, rfl, (h ⟨z, k.1⟩).mpr k.2⟩⟩
      · intro h z; rw [← Typed.code_el s z, h]; exact mem_e.trans (and_iff_right z.2)
    simp only [c]
    constructor
    · rintro ⟨s, h, k⟩; rw [← k]; exact h
    · intro h
      have q : Typed.code (sub (A i) (e i x)) = e i x := code_sub fun z hz => (mem_e.mp hz).1
      exact ⟨_, (iff_of_eq (congrArg (fun y => E y t') q)).mpr h, q⟩
theorem trace (b : L) (i : N) : ∃ t, E t (A (i+1)) ∧ ∀ x, E x (A i) → (E x t ↔ Me (j i x) b) := by
  obtain ⟨m, h⟩ := j_high b
  obtain ⟨B, hB, rfl⟩ := h (i + m + 1) (le_def.mpr ⟨i+1, by ring⟩)
  obtain ⟨t, h1, h2⟩ := trace0 m i B hB
  exact ⟨t, h1, fun x hx => by rw [h2 x hx, ← j_rs hx m, me_el hB (rs_in hx m)]⟩

theorem ext {a b : L} (h : ∀ u, Me u a ↔ Me u b) : a = b := by
  obtain ⟨m, hm⟩ := j_high a; obtain ⟨l, hl⟩ := j_high b
  obtain ⟨x, hx, rfl⟩ := hm (m + l + 1) (le_def.mpr ⟨l+1, by ring⟩)
  obtain ⟨y, hy, rfl⟩ := hl (m + l + 1) (le_def.mpr ⟨m+1, by ring⟩)
  refine congrArg _ (uext fun z => ?_)
  constructor
  · intro k; have q := sub_el hx k; rwa [← me_el hx q, h, me_el hy q] at k
  · intro k; have q := sub_el hy k; rwa [← me_el hy q, ← h, me_el hx q] at k
/-- A set all of whose members come from level i is an element of level i+1. -/
theorem collect (b : L) (i : N) (h : ∀ a, Me a b → ∃ x, E x (A i) ∧ a = j i x) :
    ∃ t, E t (A (i+1)) ∧ b = j (i+1) t ∧ ∀ x, E x (A i) → (E x t ↔ Me (j i x) b) := by
  obtain ⟨t, h1, h2⟩ := trace b i
  refine ⟨t, h1, ext fun u => ?_, h2⟩
  rw [me_set h1]
  constructor
  · intro k; obtain ⟨x, hx, rfl⟩ := h u k; exact ⟨x, (h2 x hx).mpr k, rfl⟩
  · rintro ⟨x, k, rfl⟩; exact (h2 x (sub_el h1 k)).mp k

/-! ## The axioms other than Rank and Separation -/

/-- The set of all elements of level i. -/
noncomputable def R (i : N) : L := j (i+1) (A i)
@[pdf] theorem Df.R' {X : Type} [Cd X] {f : X → N} (h : Df f) : Df fun x => R (f x) := by unfold R; pdf
theorem A_in (i : N) : E (A i) (A (i+1)) := A_S.mpr fun _ h => h
theorem me_R {i : N} {a : L} : Me a (R i) ↔ ∃ x, E x (A i) ∧ a = j i x := me_set (A_in i) a
theorem R_trans (i : N) : IsTransitive Me (R i) := by
  intro z hz a ha
  obtain ⟨x, hx, rfl⟩ := me_R.mp hz
  obtain ⟨y, hy, rfl⟩ := (me_same hx a).mp ha
  exact me_R.mpr ⟨y, (mem_e.mp hy).1, rfl⟩
theorem in_R (a : L) : ∃ i, Included Me a (R i) := by
  obtain ⟨m, h⟩ := j_high a
  obtain ⟨B, hB, rfl⟩ := h (m+1) (le_def.mpr ⟨1, rfl⟩)
  exact ⟨m, fun u k => by obtain ⟨x, hx, q⟩ := (me_set hB u).mp k; exact me_R.mpr ⟨x, sub_el hB hx, q⟩⟩

noncomputable def z0 : L := j 0 (Typed.Int.el Typed.zero)
theorem emp : ∀ x, ¬ Me x z0 := by
  intro a h
  obtain ⟨u, k, _⟩ := (me_n' _ _).mp h
  rw [Typed.bits_zero] at k; exact k

theorem pairs : HasPairs Me := by
  intro a b
  obtain ⟨m, hm⟩ := j_high a; obtain ⟨l, hl⟩ := j_high b
  obtain ⟨x, hx, rfl⟩ := hm (m + l) (le_def.mpr ⟨l, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := hl (m + l) (le_def.mpr ⟨m, by ring⟩)
  have s : E (Typed.up2 x y) (A (m+l+1)) := A_S.mpr fun z h => by
    rcases (Typed.up2_mem _ _ _).mp h with rfl | rfl <;> assumption
  refine ⟨j _ _, fun u => (me_set s _).trans ?_⟩
  constructor
  · rintro ⟨z, h, rfl⟩
    rcases (Typed.up2_mem _ _ _).mp h with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, (Typed.up2_mem _ _ _).mpr (.inl rfl), rfl⟩
    · exact ⟨y, (Typed.up2_mem _ _ _).mpr (.inr rfl), rfl⟩

theorem unions : HasUnions Me := by
  intro a
  obtain ⟨m, hm⟩ := j_high a
  obtain ⟨S, hS, rfl⟩ := hm (m+1+1) (le_def.mpr ⟨1+1, by ring⟩)
  let S' : Typed.Pow (Typed.Pow (El (A m))) := ⟨fun s => E (Typed.code s) S, S, fun _ => Iff.rfl⟩
  have d : Typed.Dp fun x : El (A m) => ∃ s, S' s ∧ s x := by dt
  obtain ⟨t, k1, k2⟩ := col d
  refine ⟨j (m+1) t, fun u => (me_set (A_S.mpr k1) _).trans ?_⟩
  constructor
  · rintro ⟨x, h, rfl⟩
    have hx := k1 x h
    obtain ⟨B, h1, h2⟩ := (k2 ⟨x, hx⟩).mp h
    have h1 : E (Typed.code B) S := h1
    have q := sub_el hS h1
    exact ⟨_, (me_el hS q).mpr h1, (me_el q hx).mpr ((Typed.code_el B ⟨x, hx⟩).mpr h2)⟩
  · rintro ⟨v, h, k⟩
    obtain ⟨B, h1, rfl⟩ := (me_set hS _).mp h
    have q := sub_el hS h1
    obtain ⟨x, h2, rfl⟩ := (me_set q _).mp k
    refine ⟨x, (k2 ⟨x, sub_el q h2⟩).mpr ⟨sub (A m) B, ?_, h2⟩, rfl⟩
    change E (Typed.code _) S; rw [code_sub (A_S.mp q)]; exact h1

theorem powers : HasPowerSets Me := by
  intro a
  obtain ⟨m, hm⟩ := j_high a
  obtain ⟨S, hS, rfl⟩ := hm (m+1) (le_def.mpr ⟨1, rfl⟩)
  have h0 := dMem (A m) S
  obtain ⟨S', hS'⟩ : ∃ S' : El (A m) → Prop, S' = fun x => E x.1 S := ⟨_, rfl⟩
  have h0 : Typed.Dp S' := by rw [hS']; exact dMem _ _
  have d : Typed.Dp fun B : Typed.Pow (El (A m)) => ∀ x, B x → S' x := by dt
  obtain ⟨t, k1, k2⟩ := col2 d
  have ht : E t (A (m+1+1)) := A_S.mpr fun z hz => A_S.mpr (k1 z hz)
  refine ⟨j (m+1+1) t, fun u => (me_set ht _).trans ?_⟩
  subst hS'
  constructor
  · rintro ⟨B, h, rfl⟩ v k
    have q := sub_el ht h
    obtain ⟨x, h1, rfl⟩ := (me_set q _).mp k
    have := k2 (sub (A m) B); rw [code_sub (A_S.mp q)] at this
    exact (me_el hS (sub_el q h1)).mpr (this.mp h ⟨x, sub_el q h1⟩ h1)
  · intro h
    obtain ⟨B, h1, h2, h3⟩ := collect u m (fun v k => by
      obtain ⟨x, hx, q⟩ := (me_set hS _).mp (h v k); exact ⟨x, sub_el hS hx, q⟩)
    refine ⟨B, ?_, h2⟩
    have := k2 (sub (A m) B); rw [code_sub (A_S.mp h1)] at this
    exact this.mpr fun x hx => (me_el hS x.2).mp (h _ ((h3 x.1 x.2).mp hx))

theorem infinity : ∃ a, (∃ e, (∀ x, ¬ Me x e) ∧ Me e a) ∧
    ∀ x, Me x a → ∃ y, Me y a ∧ Successor Me x y := by
  refine ⟨R 0, ⟨_, emp, me_R.mpr ⟨_, n_in _, rfl⟩⟩, fun a ha => ?_⟩
  obtain ⟨v, hv, rfl⟩ := me_R.mp ha
  obtain ⟨v, rfl⟩ := A_z.mp hv
  obtain ⟨w, hw⟩ := Typed.bits_onto (t := (Typed.bits v).ins v) (k := Typed.S v) (by
    rintro x (rfl | h)
    · exact .refl _
    · exact (Typed.bits_lt v x h).succ)
  refine ⟨j 0 (Typed.Int.el w), me_R.mpr ⟨_, n_in _, rfl⟩, fun z => (me_n' w z).trans ?_⟩
  rw [me_n', hw]
  constructor
  · rintro ⟨y, rfl | h, rfl⟩
    · exact .inr rfl
    · exact .inl ⟨y, h, rfl⟩
  · rintro (⟨y, h, rfl⟩ | rfl)
    · exact ⟨y, .inr h, rfl⟩
    · exact ⟨v, .inl rfl, rfl⟩

/-- The trace on the numbers. -/
theorem traceN (a : L) : Typed.Dp fun n : Typed.N => Me (j 0 (Typed.Int.el n)) a := by
  obtain ⟨t, _, h⟩ := trace a 0
  exact ⟨t, fun n => (h _ (n_in n)).symm⟩

theorem foundation (a : L) (h : ∃ x, Me x a) : ∃ y, Me y a ∧ ∀ z, Me z y → ¬ Me z a := by
  obtain ⟨u, hu⟩ := h; obtain ⟨i, x, hx, rfl⟩ := j_cases u
  obtain ⟨i, ⟨x, hx, h⟩, low⟩ := least (P := fun i => ∃ x, E x (A i) ∧ Me (j i x) a) (by pdf) ⟨x, hx, hu⟩
  rcases cases i with rfl | ⟨i, rfl⟩
  · obtain ⟨n, rfl⟩ := A_z.mp hx
    obtain ⟨m, hm, k⟩ := Typed.least (traceN a) (n := n) h
    refine ⟨_, hm, fun z hz => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (me_n' m z).mp hz
    exact k y (Typed.bits_lt m y hy)
  · refine ⟨_, h, fun z hz hz' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (me_set hx z).mp hz
    exact low i (lt_succ.mpr le_rfl) ⟨y, sub_el hx hy, hz'⟩

theorem not_self (a : L) : ¬ Me a a := by
  intro h
  obtain ⟨p, hp⟩ := pairs a a
  have hp : ∀ x, Me x p ↔ x = a := fun x => (hp x).trans or_self_iff
  obtain ⟨y, hy, k⟩ := foundation p ⟨a, (hp a).mpr rfl⟩
  obtain rfl := (hp y).mp hy
  exact k _ h hy
end PAProof.Up
