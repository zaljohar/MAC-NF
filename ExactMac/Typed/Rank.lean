import ExactMac.Typed.Limit

/-!
# Rank

The finite stages have codes d 0, d 1, ... in the numbers, where the code
of the next stage lists the codes of all subsets. They are followed by the
sets of all elements of levels zero, one, and so on.
-/

namespace ExactMac.Typed
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
  StrictHomogeneity.CoherentTagged StrictHomogeneity.DefinableMaps
variable [G : Gnd]

theorem code_power (v : N) : ∃ w, ∀ k, (∀ u, bits k u ↔ ∀ x, bits u x → bits v x) ↔ k = w := by
  obtain ⟨w, hw⟩ := bits_onto (t := ⟨fun u => ∀ x, bits u x → bits v x, by dt⟩) (k := S v)
    fun u h => (bits_mono h).S'
  refine ⟨w, fun k => ⟨fun h => bits_inj (hw ▸ Pow.ext h), ?_⟩⟩
  rintro rfl u; rw [hw]
noncomputable def cp (v : N) : N := Classical.choose (code_power v)
theorem cp_spec {v k : N} : (∀ u, bits k u ↔ ∀ x, bits u x → bits v x) ↔ k = cp v :=
  Classical.choose_spec (code_power v) k
theorem bits_cp (v u : N) : bits (cp v) u ↔ ∀ x, bits u x → bits v x := cp_spec.mpr rfl u
theorem Df.cp0 : Df cp := Df.of_graph
  (R := fun v k => ∀ u, Typed.bits k u ↔ ∀ x, Typed.bits u x → Typed.bits v x) (by dt) fun _ _ => eq_comm.trans cp_spec.symm

noncomputable def d : N → N := Classical.choose (iterate zero Df.cp0)
theorem Df.d0 : Df d := (Classical.choose_spec (iterate zero Df.cp0)).1
@[tfn] theorem Df.d {X : Type} [Int X] {f : X → N} (hf : Df f) : Df fun x => d (f x) := Df.d0.comp hf
theorem d_zero : d zero = zero := (Classical.choose_spec (iterate zero Df.cp0)).2.1
theorem d_S (n : N) : d (S n) = cp (d n) := (Classical.choose_spec (iterate zero Df.cp0)).2.2 n

/-- Every code belongs to a finite stage. -/
theorem d_covers : ∀ u, ∀ w, LE w u → bits (d (S u)) w := by
  refine ind (by dt) (fun w h => ?_) fun u ih w h => ?_
  · rw [d_S, bits_cp]
    exact fun x k => absurd ((bits_lt w x k).trans h) (not_lt_zero x)
  · rw [d_S, bits_cp]
    exact fun x k => ih x (LT.of_S ((bits_lt w x k).trans h))

/-- The finite stages. -/
noncomputable def h (m : N) : L := j 0 (d m)
theorem me_h {m : N} {a : L} : Me a (h m) ↔ ∃ u : N, bits (d m) u ∧ a = j 0 u := me_same (i := 0) _ _
theorem me_code {u v : N} : Me (j 0 u) (j 0 v) ↔ bits v u := me_pt (i := 0) u v
theorem sub_code {u v : N} : Included Me (j 0 u) (j 0 v) ↔ ∀ x, bits u x → bits v x := by
  constructor
  · exact fun h x k => me_code.mp (h _ (me_code.mpr k))
  · intro h a k
    obtain ⟨x, k1, rfl⟩ := (me_same (i := 0) u a).mp k
    exact me_code.mpr (h x k1)
theorem h_power (m : N) : IsPowerSet Me (h (S m)) (h m) := by
  intro z
  constructor
  · intro k
    obtain ⟨u, k1, rfl⟩ := me_h.mp k
    rw [d_S, bits_cp] at k1
    exact sub_code.mpr k1
  · intro k
    have q := collect z 0 (fun a ha => by
      obtain ⟨u, _, q⟩ := me_h.mp (k a ha); exact ⟨u, q⟩) ext
    obtain ⟨w, hw⟩ := bits_onto (t := ⟨fun x : N => Me (j 0 x) z, trace z 0⟩) (k := d m)
      fun x hx => bits_lt _ _ (me_code.mp (k _ hx))
    have : z = j 0 w := by
      rw [q, ← j_e (i := 0) w]; exact congrArg (j 1) hw.symm
    subst this
    refine me_h.mpr ⟨w, ?_, rfl⟩
    rw [d_S, bits_cp]; exact sub_code.mp k
theorem h_empty (x : L) : ¬ Me x (h zero) := by
  unfold h; rw [d_zero]; exact emp x

theorem power_lt {a b : L} (p : IsPowerSet Me b a) (t : IsTransitive Me a) :
    IsTransitive Me b ∧ Proper Me a b := by
  have ab : Included Me a b := fun x hx => (p x).mpr (t x hx)
  exact ⟨fun z hz x hx => ab x ((p z).mp hz x hx), ab, fun k =>
    not_self a (k a ((p a).mpr fun _ h => h))⟩
theorem pinc {a b c : L} (h : Proper Me a b) (k : Included Me b c) : Proper Me a c :=
  ⟨fun x hx => k x (h.1 x hx), fun l => h.2 fun x hx => l x (k x hx)⟩

theorem inc_h {u v : L} : Included Me u v ↔ ∀ x, Me x u → Me x v := Iff.rfl
theorem h_trans (m : N) : IsTransitive Me (h m) := by
  have key : ∀ m, ∀ u x, bits (d m) u → bits u x → bits (d m) x := by
    refine ind (by dt) (fun u x k => ?_) fun m ih u x k l => ?_
    · rw [d_zero, bits_zero] at k; exact k.elim
    · rw [d_S, bits_cp] at k ⊢
      exact fun y hy => ih x y (k x l) hy
  intro z hz a ha
  obtain ⟨u, k, rfl⟩ := me_h.mp hz
  obtain ⟨x, l, rfl⟩ := (me_same (i := 0) u a).mp ha
  exact me_h.mpr ⟨x, key m u x k l, rfl⟩
theorem h_step (m : N) : Proper Me (h m) (h (S m)) := (power_lt (h_power m) (h_trans m)).2
theorem h_mono {m n : N} (l : LE m n) : Included Me (h m) (h n) := by
  have key : LE m n → ∀ x, bits (d m) x → bits (d n) x := by
    refine ind (P := fun n => LE m n → ∀ x, bits (d m) x → bits (d n) x) (by dt) ?_ ?_ n
    · intro l; rw [l.antisymm (zero_le m)]; exact fun _ h => h
    · intro n ih l x k
      rcases l.eq_or_lt with rfl | l
      · exact k
      · exact me_code.mp ((h_step n).1 _ (me_code.mpr (ih l.of_S x k)))
  exact sub_code.mpr (key l)
theorem h_lt {m n : N} (l : LT m n) : Proper Me (h m) (h n) := pinc (h_step m) (h_mono l)
theorem h_le {m n : N} (k : Included Me (h m) (h n)) : LE m n :=
  not_lt.mp fun l => (h_lt l).2 k

theorem h_R (m : N) (i : ℕ) : Included Me (h m) (R i) := by
  intro a ha
  obtain ⟨u, _, rfl⟩ := me_h.mp ha
  exact me_R.mpr ⟨up (Nat.zero_le i) u, (j_up _ _).symm⟩
theorem R_power (i : ℕ) : IsPowerSet Me (R (i+1)) (R i) := by
  intro z
  constructor
  · intro k a ha
    obtain ⟨x, rfl⟩ := me_R.mp k
    obtain ⟨y, _, rfl⟩ := (me_set x a).mp ha; exact me_R.mpr ⟨y, rfl⟩
  · intro k
    exact me_R.mpr ⟨_, collect z i (fun a ha => me_R.mp (k a ha)) ext⟩
theorem R_step (i : ℕ) : Proper Me (R i) (R (i+1)) := (power_lt (R_power i) (R_trans i)).2
theorem R_mono {i k : ℕ} (l : i ≤ k) : Included Me (R i) (R k) := by
  induction k, l using Nat.le_induction with
  | base => exact fun _ h => h
  | succ k _ ih => exact fun x hx => (R_step k).1 x (ih x hx)
theorem R_lt {i k : ℕ} (l : i < k) : Proper Me (R i) (R k) := pinc (R_step i) (R_mono l)
theorem hR (m : N) (i : ℕ) : Proper Me (h m) (R i) := pinc (h_step m) (h_R _ i)
theorem h_union (a : L) : Me a (R 0) ↔ ∃ m, Me a (h m) := by
  constructor
  · intro k
    obtain ⟨u, rfl⟩ := me_R.mp k
    exact ⟨S u, me_h.mpr ⟨u, d_covers u u (.refl _), rfl⟩⟩
  · exact fun ⟨m, k⟩ => h_R m 0 a k

/-- The finite stages together with the first i+1 levels. -/
theorem segment (i : ℕ) : ∃ H, ∀ a, Me a H ↔ (∃ m, a = h m) ∨ ∃ k, k < i+1 ∧ a = R k := by
  have dv : Dp fun x : D (i+1) => ∃ m : N, up (Nat.zero_le (i+1)) (d m : D 0) = x := by
    have k : Df fun m : N => up (Nat.zero_le (i+1)) (d m : D 0) :=
      Df.comp (A := N) (B := D 0) (Df.up0 (Nat.zero_le (i+1))) Df.d0
    dt [k]
  have dw : ∀ k, Dp fun x : D (i+1) => j (i+1) x = R k := by
    intro k
    by_cases q : ∃ y : D (i+1), j (i+1) y = R k
    · obtain ⟨y, hy⟩ := q
      exact (Dp.sing y).congr fun x => ⟨fun h => j_inj (h.trans hy.symm), fun h => h ▸ hy⟩
    · exact (Dp.const False).congr fun x => ⟨fun h => q ⟨x, h⟩, False.elim⟩
  refine ⟨j (i+2) (cls' ⟨fun x => (∃ m : N, up (Nat.zero_le (i+1)) (d m : D 0) = x) ∨
    ∃ k, k < i+1 ∧ j (i+1) x = R k, dv.or (Dp.fin dw (i+1))⟩), fun a => (me_set' _ _).trans ?_⟩
  constructor
  · rintro ⟨x, ⟨m, rfl⟩ | ⟨k, l, q⟩, rfl⟩
    · exact .inl ⟨m, j_up _ _⟩
    · exact .inr ⟨k, l, q⟩
  · rintro (⟨m, rfl⟩ | ⟨k, l, rfl⟩)
    · exact ⟨_, .inl ⟨m, rfl⟩, (j_up _ _).symm⟩
    · have : R k = j (i+1) (up (Nat.succ_le_of_lt l) (cls' (Un (D k)))) := (j_up _ _).symm
      exact ⟨_, .inr ⟨k, l, this.symm⟩, this⟩

theorem stage (i : ℕ) : Stage Me (R i) := by
  classical
  obtain ⟨H, hH⟩ := segment i
  have hm : ∀ m, Me (h m) H := fun m => (hH _).mpr (.inl ⟨m, rfl⟩)
  have hk : ∀ k, k ≤ i → Me (R k) H := fun k l => (hH _).mpr (.inr ⟨k, by omega, rfl⟩)
  have idx : ∀ A, Dp fun m : N => Me (h m) A := fun A =>
    Dp.comp (A := N) (B := D 0) (trace A 0) Df.d0
  refine ⟨H, ⟨⟨_, hm zero, h_empty⟩, ?_, ?_, ?_, ?_⟩, hk i (le_refl _)⟩
  · intro a ha b hb n
    rcases (hH a).mp ha with ⟨m, rfl⟩ | ⟨k, l, rfl⟩ <;>
      rcases (hH b).mp hb with ⟨m', rfl⟩ | ⟨k', l', rfl⟩
    · exact h_mono ((LE.total m' m).resolve_right fun l => n (h_lt l).1)
    · exact absurd (h_R m k') n
    · exact h_R m' k
    · exact R_mono (by by_contra c; exact n (R_mono (by omega)))
  · rintro A hA ⟨a, ha⟩
    by_cases q : ∃ m, Me (h m) A
    · obtain ⟨m, k⟩ := q
      obtain ⟨m, k, low⟩ := least (idx A) k
      refine ⟨_, k, fun s hs => ?_⟩
      rcases (hH s).mp (hA s hs) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
      · exact h_mono (not_lt.mp fun l => low n l hs)
      · exact h_R m n
    · have q' : ∃ k, Me (R k) A := by
        rcases (hH a).mp (hA a ha) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
        · exact absurd ⟨n, ha⟩ q
        · exact ⟨n, ha⟩
      refine ⟨_, Nat.find_spec q', fun s hs => ?_⟩
      rcases (hH s).mp (hA s hs) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
      · exact absurd ⟨n, hs⟩ q
      · exact R_mono (Nat.find_min' q' hs)
  · intro a ha b hb ⟨p, im⟩
    have done : ∀ c, Me c H → Proper Me a c → IsPowerSet Me c a → Included Me c b → IsPowerSet Me b a := by
      intro c hc pc pw cb
      have : c = b := ext fun u => ⟨cb u, im c hc pc u⟩
      exact this ▸ pw
    rcases (hH a).mp ha with ⟨m, rfl⟩ | ⟨k, l, rfl⟩
    · refine done _ (hm (S m)) (h_step m) (h_power m) ?_
      rcases (hH b).mp hb with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
      · exact h_mono ((LE.total n m).elim (fun l => absurd (h_mono l) p.2) id)
      · exact h_R _ n
    · rcases (hH b).mp hb with ⟨n, rfl⟩ | ⟨n, l', rfl⟩
      · exact absurd (h_R n k) p.2
      · have : k < n := by by_contra c; exact p.2 (R_mono (by omega))
        exact done _ (hk (k+1) (by omega)) (R_step k) (R_power k) (R_mono this)
  · intro A hA ng
    have noR : ∀ k, ¬ Me (R k) A := by
      have : ∀ r k, k + r = i → ¬ Me (R k) A := by
        intro r
        induction r using Nat.strong_induction_on with
        | _ r ih =>
          intro k hr ha
          obtain ⟨b, hb, p⟩ := ng _ ha
          rcases (hH b).mp (hA b hb) with ⟨n, rfl⟩ | ⟨n, l, rfl⟩
          · exact p.2 (h_R n k)
          · have : k < n := by by_contra c; exact p.2 (R_mono (by omega))
            exact ih (i - n) (by omega) n (by omega) hb
      intro k ha
      rcases (hH _).mp (hA _ ha) with ⟨n, q⟩ | ⟨n, l, q⟩
      · exact (hR n k).2 (q ▸ fun _ h => h)
      · exact this (i - n) n (by omega) (q ▸ ha)
    have onlyh : ∀ a, Me a A → ∃ m, a = h m := fun a ha =>
      ((hH a).mp (hA a ha)).resolve_right fun ⟨k, _, q⟩ => noR k (q ▸ ha)
    by_cases q : ∃ m, Me (h m) A
    · refine ⟨R 0, hk 0 (Nat.zero_le _), fun u => (h_union u).trans ?_⟩
      constructor
      · rintro ⟨m, hu⟩
        by_contra c
        obtain ⟨n, hn⟩ := q
        obtain ⟨g, hg, top⟩ := greatest (idx A) (b := m) hn fun k ha =>
          not_lt.mp fun l => c ⟨_, ha, h_mono l.le _ hu⟩
        obtain ⟨b, hb, p⟩ := ng _ hg
        obtain ⟨n', rfl⟩ := onlyh b hb
        exact p.2 (h_mono (top n' hb))
      · rintro ⟨v, hv, hu⟩
        obtain ⟨m, rfl⟩ := onlyh v hv; exact ⟨m, hu⟩
    · refine ⟨h zero, hm zero, fun u => iff_of_false (h_empty u) ?_⟩
      rintro ⟨v, hv, _⟩
      obtain ⟨m, rfl⟩ := onlyh v hv; exact q ⟨m, hv⟩

/-- The whole pure theory Mac holds in the limit. -/
theorem properties : BaseProperties (Me (G := G)) where
  ext := fun _ _ h => ext h
  empty := ⟨_, emp⟩
  pair := pairs
  union := unions
  power := powers
  infinity := infinity
  foundation := foundation
  transitive := fun a => (in_R a).elim fun i h => ⟨R i, h, R_trans i⟩
  separation := separation
  rank := fun a => (in_R a).elim fun i h => ⟨R i, stage i, h⟩
end ExactMac.Typed
