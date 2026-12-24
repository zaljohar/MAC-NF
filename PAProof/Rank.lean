import PAProof.Limit

/-! # Rank in the union of the levels -/

namespace PAProof.Up
open ExactMac PAProof StrictHomogeneity.MacLane StrictHomogeneity.BoundedBoffa
  StrictHomogeneity.CoherentTagged StrictHomogeneity.DefinableMaps
open StrictHomogeneity (HasPowerSets IsPowerSet)
open ExactMac.Typed (bits d bits_lt bits_onto d_S d_zero bits_zero bits_cp d_covers LE LT zero)
variable [G : PAProof.Gnd] [W : Typed.Gnd] [cU : Cd Typed.U] [dE : DE]
abbrev Nn := Typed.N

/-- The finite stages. -/
noncomputable def jn (u : Nn) : L := j 0 (Typed.Int.el u)
noncomputable def h (m : Nn) : L := jn (d m)
theorem jn_R {u : Nn} : Me (jn u) (R 0) := me_R.mpr ⟨_, n_in u, rfl⟩
theorem me_jn (v : Nn) (a : L) : Me a (jn v) ↔ ∃ u : Nn, bits v u ∧ a = jn u := me_n' v a
theorem me_h {m : Nn} {a : L} : Me a (h m) ↔ ∃ u : Nn, bits (d m) u ∧ a = jn u := me_jn _ _
theorem me_code {u v : Nn} : Me (jn u) (jn v) ↔ bits v u := me_n u v
theorem sub_code {u v : Nn} : Included Me (jn u) (jn v) ↔ ∀ x, bits u x → bits v x := by
  constructor
  · exact fun h x k => me_code.mp (h _ (me_code.mpr k))
  · intro h a k
    obtain ⟨x, k1, rfl⟩ := (me_jn u a).mp k
    exact me_code.mpr (h x k1)
theorem h_power (m : Nn) : IsPowerSet Me (h (Typed.S m)) (h m) := by
  intro z
  constructor
  · intro k
    obtain ⟨u, k1, rfl⟩ := me_h.mp k
    rw [d_S, bits_cp] at k1
    exact sub_code.mpr k1
  · intro k
    obtain ⟨t, ht, q, hq⟩ := collect z 0 (fun a ha => by
      obtain ⟨u, _, q⟩ := me_h.mp (k a ha); exact ⟨_, n_in u, q⟩)
    obtain ⟨w, hw⟩ := bits_onto (t := ⟨fun x : Nn => Me (jn x) z, traceN z⟩) (k := d m)
      fun x hx => bits_lt _ _ (me_code.mp (k _ hx))
    have : z = jn w := ext fun a => by
      rw [me_jn, hw]
      constructor
      · intro ha; obtain ⟨u, _, rfl⟩ := me_h.mp (k a ha); exact ⟨u, ha, rfl⟩
      · rintro ⟨u, ha, rfl⟩; exact ha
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
theorem h_trans (m : Nn) : IsTransitive Me (h m) := by
  have key : ∀ m, ∀ u x, bits (d m) u → bits u x → bits (d m) x := by
    refine Typed.ind (by dt) (fun u x k => ?_) fun m ih u x k l => ?_
    · rw [d_zero, bits_zero] at k; exact k.elim
    · rw [d_S, bits_cp] at k ⊢
      exact fun y hy => ih x y (k x l) hy
  intro z hz a ha
  obtain ⟨u, k, rfl⟩ := me_h.mp hz
  obtain ⟨x, l, rfl⟩ := (me_jn u a).mp ha
  exact me_h.mpr ⟨x, key m u x k l, rfl⟩
theorem h_step (m : Nn) : Proper Me (h m) (h (Typed.S m)) := (power_lt (h_power m) (h_trans m)).2
theorem h_mono {m n : Nn} (l : LE m n) : Included Me (h m) (h n) := by
  have key : LE m n → ∀ x, bits (d m) x → bits (d n) x := by
    refine Typed.ind (P := fun n => LE m n → ∀ x, bits (d m) x → bits (d n) x) (by dt) ?_ ?_ n
    · intro l; rw [l.antisymm (Typed.zero_le m)]; exact fun _ h => h
    · intro n ih l x k
      rcases l.eq_or_lt with rfl | l
      · exact k
      · exact me_code.mp ((h_step n).1 _ (me_code.mpr (ih l.of_S x k)))
  exact sub_code.mpr (key l)
theorem h_lt {m n : Nn} (l : LT m n) : Proper Me (h m) (h n) := pinc (h_step m) (h_mono l)
theorem h_le {m n : Nn} (k : Included Me (h m) (h n)) : LE m n :=
  Typed.not_lt.mp fun l => (h_lt l).2 k

theorem R_power (i : N) : IsPowerSet Me (R (i+1)) (R i) := by
  intro z
  constructor
  · intro k a ha
    obtain ⟨x, hx, rfl⟩ := me_R.mp k
    obtain ⟨y, hy, rfl⟩ := (me_set hx a).mp ha; exact me_R.mpr ⟨y, sub_el hx hy, rfl⟩
  · intro k
    obtain ⟨t, ht, q, _⟩ := collect z i (fun a ha => me_R.mp (k a ha))
    exact me_R.mpr ⟨t, ht, q⟩
theorem R_step (i : N) : Proper Me (R i) (R (i+1)) := (power_lt (R_power i) (R_trans i)).2
theorem R_mono {i k : N} (l : i ≤ k) : Included Me (R i) (R k) := by
  obtain ⟨n, rfl⟩ := le_def.mp l
  unfold Included
  refine ind (P := fun n => ∀ x, Me x (R i) → Me x (R (i+n))) (by pdf) (by rw [add_zero]; exact fun _ h => h) ?_ n
  intro n ih x hx; rw [← add_assoc]; exact (R_step _).1 x (ih x hx)
theorem h_R (m : Nn) (i : N) : Included Me (h m) (R i) := by
  intro a ha
  obtain ⟨u, _, rfl⟩ := me_h.mp ha
  exact R_mono (zero_le' i) _ jn_R
theorem R_lt {i k : N} (l : i < k) : Proper Me (R i) (R k) := pinc (R_step i) (R_mono (lt_iff.mp l))
theorem hR (m : Nn) (i : N) : Proper Me (h m) (R i) := pinc (h_step m) (h_R _ i)
theorem h_union (a : L) : Me a (R 0) ↔ ∃ m, Me a (h m) := by
  constructor
  · intro k
    obtain ⟨u, hu, rfl⟩ := me_R.mp k
    obtain ⟨u, rfl⟩ := A_z.mp hu
    exact ⟨Typed.S u, me_h.mpr ⟨u, d_covers u u (.refl _), rfl⟩⟩
  · exact fun ⟨m, k⟩ => h_R m 0 a k

/-- The set of all finite stages. -/
theorem finite_stages : ∃ H, ∀ a, Me a H ↔ ∃ m, a = h m := by
  have dv : Typed.Dp fun x : Nn => ∃ m : Nn, d m = x := by dt
  have k := Typed.code_mem ⟨_, dv⟩
  have ht : E (Typed.code ⟨_, dv⟩) (A (0+1)) := A_S.mpr fun z hz => by
    obtain ⟨u, rfl, _⟩ := (k z).mp hz; exact n_in u
  refine ⟨j (0+1) (Typed.code ⟨_, dv⟩), fun a => (me_set ht a).trans ?_⟩
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨_, rfl, m, rfl⟩ := (k x).mp hx; exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨_, (k _).mpr ⟨_, rfl, m, rfl⟩, rfl⟩
/-- Adding one element to a set. -/
theorem add1 (H b : L) : ∃ H', ∀ a, Me a H' ↔ Me a H ∨ a = b := by
  obtain ⟨s, hs⟩ := pairs b b
  obtain ⟨p, hp⟩ := pairs H s
  obtain ⟨H', hH⟩ := unions p
  refine ⟨H', fun a => (hH a).trans ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, k⟩
    rcases (hp v).mp hv with rfl | rfl
    · exact .inl k
    · exact .inr (((hs a).mp k).elim id id)
  · rintro (k | rfl)
    · exact ⟨H, (hp _).mpr (.inl rfl), k⟩
    · exact ⟨s, (hp _).mpr (.inr rfl), (hs _).mpr (.inl rfl)⟩
/-- The finite stages together with the first i+1 levels. -/
theorem segment (i : N) : ∃ H, ∀ a, Me a H ↔ (∃ m, a = h m) ∨ ∃ k, k < i+1 ∧ a = R k := by
  obtain ⟨H0, h0⟩ := finite_stages
  have : ∃ H, ∀ a, Me a H ↔ Me a H0 ∨ ∃ k, k < i ∧ a = R k := by
    refine ind (P := fun i => ∃ H, ∀ a, Me a H ↔ Me a H0 ∨ ∃ k, k < i ∧ a = R k) (by pdf) ?_ ?_ i
    · exact ⟨H0, fun a => ⟨.inl, fun k => k.elim id fun ⟨k, l, _⟩ => absurd l (not_lt.mpr (zero_le' k))⟩⟩
    · rintro i ⟨H, hH⟩
      obtain ⟨H', h'⟩ := add1 H (R i)
      refine ⟨H', fun a => (h' a).trans ?_⟩
      rw [hH]
      constructor
      · rintro ((k | ⟨k, l, q⟩) | q)
        · exact .inl k
        · exact .inr ⟨k, l.trans (lt_succ.mpr le_rfl), q⟩
        · exact .inr ⟨i, lt_succ.mpr le_rfl, q⟩
      · rintro (k | ⟨k, l, q⟩)
        · exact .inl (.inl k)
        · rcases (lt_succ.mp l).lt_or_eq with l | rfl
          · exact .inl (.inr ⟨k, l, q⟩)
          · exact .inr q
  obtain ⟨H, hH⟩ := this
  obtain ⟨H', h'⟩ := add1 H (R i)
  refine ⟨H', fun a => (h' a).trans ?_⟩
  rw [hH, h0]
  constructor
  · rintro ((k | ⟨k, l, q⟩) | q)
    · exact .inl k
    · exact .inr ⟨k, l.trans (lt_succ.mpr le_rfl), q⟩
    · exact .inr ⟨i, lt_succ.mpr le_rfl, q⟩
  · rintro (k | ⟨k, l, q⟩)
    · exact .inl (.inl k)
    · rcases (lt_succ.mp l).lt_or_eq with l | rfl
      · exact .inl (.inr ⟨k, l, q⟩)
      · exact .inr q

theorem stage (i : N) : Stage Me (R i) := by
  classical
  obtain ⟨H, hH⟩ := segment i
  have hm : ∀ m, Me (h m) H := fun m => (hH _).mpr (.inl ⟨m, rfl⟩)
  have hk : ∀ k, k ≤ i → Me (R k) H := fun k l => (hH _).mpr (.inr ⟨k, lt_succ.mpr l, rfl⟩)
  have idx : ∀ A, Typed.Dp fun m : Nn => Me (h m) A := fun A => Typed.Dp.comp (traceN A) Typed.Df.d0
  refine ⟨H, ⟨⟨_, hm zero, h_empty⟩, ?_, ?_, ?_, ?_⟩, hk i (le_refl _)⟩
  · intro a ha b hb n
    rcases (hH a).mp ha with ⟨m, rfl⟩ | ⟨k, l, rfl⟩ <;>
      rcases (hH b).mp hb with ⟨m', rfl⟩ | ⟨k', l', rfl⟩
    · exact h_mono ((LE.total m' m).resolve_right fun l => n (h_lt l).1)
    · exact absurd (h_R m k') n
    · exact h_R m' k
    · exact R_mono (not_lt.mp fun l => n (R_mono l.le))
  · rintro A hA ⟨a, ha⟩
    by_cases q : ∃ m, Me (h m) A
    · obtain ⟨m, k⟩ := q
      obtain ⟨m, k, low⟩ := Typed.least (idx A) k
      refine ⟨_, k, fun s hs => ?_⟩
      rcases (hH s).mp (hA s hs) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
      · exact h_mono (Typed.not_lt.mp fun l => low n l hs)
      · exact h_R m n
    · have q' : ∃ k, Me (R k) A := by
        rcases (hH a).mp (hA a ha) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
        · exact absurd ⟨n, ha⟩ q
        · exact ⟨n, ha⟩
      obtain ⟨k, hk'⟩ := q'
      obtain ⟨k, hk', low⟩ := PAProof.least (P := fun k => Me (R k) A) (by pdf) hk'
      refine ⟨_, hk', fun s hs => ?_⟩
      rcases (hH s).mp (hA s hs) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
      · exact absurd ⟨n, hs⟩ q
      · exact R_mono (not_lt.mp fun l => low n l hs)
  · intro a ha b hb ⟨p, im⟩
    have done : ∀ c, Me c H → Proper Me a c → IsPowerSet Me c a → Included Me c b → IsPowerSet Me b a := by
      intro c hc pc pw cb
      have : c = b := ext fun u => ⟨cb u, im c hc pc u⟩
      exact this ▸ pw
    rcases (hH a).mp ha with ⟨m, rfl⟩ | ⟨k, l, rfl⟩
    · refine done _ (hm (Typed.S m)) (h_step m) (h_power m) ?_
      rcases (hH b).mp hb with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
      · exact h_mono ((LE.total n m).elim (fun l => absurd (h_mono l) p.2) id)
      · exact h_R _ n
    · rcases (hH b).mp hb with ⟨n, rfl⟩ | ⟨n, l', rfl⟩
      · exact absurd (h_R n k) p.2
      · have : k < n := not_le.mp fun c => p.2 (R_mono c)
        exact done _ (hk (k+1) ((lt_iff.mp this).trans (lt_succ.mp l'))) (R_step k) (R_power k) (R_mono (lt_iff.mp this))
  · intro A hA ng
    have noR : ∀ k, ¬ Me (R k) A := by
      have low : ∀ k, Me (R k) A → k < i + 1 := fun k ha => by
        rcases (hH _).mp (hA _ ha) with ⟨n, q⟩ | ⟨n, l, q⟩
        · exact ((hR n k).2 (q ▸ fun _ h => h)).elim
        · exact (not_lt.mp fun l' => (R_lt l').2 (q ▸ fun _ h => h)).trans_lt l
      have main : ∀ r k, i < k + r → ¬ Me (R k) A := by
        refine PAProof.ind (P := fun r => ∀ k, i < k + r → ¬ Me (R k) A) (by pdf) ?_ ?_
        · intro k l ha; rw [add_zero] at l; exact absurd (lt_succ.mp (low k ha)) (not_le.mpr l)
        · intro r ih k l ha
          obtain ⟨b, hb, p⟩ := ng _ ha
          rcases (hH b).mp (hA b hb) with ⟨n, rfl⟩ | ⟨n, _, rfl⟩
          · exact p.2 (h_R n k)
          · have : k < n := not_le.mp fun c => p.2 (R_mono c)
            exact ih n (l.trans_le (by
              rw [show k + (r+1) = k + 1 + r by ring]; exact add_le_add_left (lt_iff.mp this) r)) hb
      exact fun k => main (i+1) k (lt_iff.mpr (le_def.mpr ⟨k, by ring⟩))
    have onlyh : ∀ a, Me a A → ∃ m, a = h m := fun a ha =>
      ((hH a).mp (hA a ha)).resolve_right fun ⟨k, _, q⟩ => noR k (q ▸ ha)
    by_cases q : ∃ m, Me (h m) A
    · refine ⟨R 0, hk 0 (zero_le' _), fun u => (h_union u).trans ?_⟩
      constructor
      · rintro ⟨m, hu⟩
        by_contra c
        obtain ⟨n, hn⟩ := q
        obtain ⟨g, hg, top⟩ := Typed.greatest (idx A) (b := m) hn fun k ha =>
          Typed.not_lt.mp fun l => c ⟨_, ha, h_mono l.le _ hu⟩
        obtain ⟨b, hb, p⟩ := ng _ hg
        obtain ⟨n', rfl⟩ := onlyh b hb
        exact p.2 (h_mono (top n' hb))
      · rintro ⟨v, hv, hu⟩
        obtain ⟨m, rfl⟩ := onlyh v hv; exact ⟨m, hu⟩
    · refine ⟨h zero, hm zero, fun u => iff_of_false (h_empty u) ?_⟩
      rintro ⟨v, hv, _⟩
      obtain ⟨m, rfl⟩ := onlyh v hv; exact q ⟨m, hv⟩

end PAProof.Up
