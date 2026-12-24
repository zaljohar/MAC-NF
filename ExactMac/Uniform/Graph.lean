import ExactMac.Uniform.Tower

/-!
# A graph with sequences of earlier neighbours

This is the birth construction of the Mac_F manuscript. Vertices are the
least set of codes closed under forming a node from a colour, a label and a
sequence of earlier vertices of compatible colours. Colours consist of a
ray below a standard bound, a height, and at height zero a member of the
power type attached to the ray. The set of vertices is one internal set.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd] [H : Twr]

/-- Ray, height and tip. -/
abbrev Col := N × N × T (S ht)

/-- Same ray and consecutive heights. -/
def Fit (c d : Col) : Prop := c.1 = d.1 ∧ (c.2.1 = S d.2.1 ∨ d.2.1 = S c.2.1)
@[dfn] theorem Dp.fit {X : Type} [Int X] {c d : X → Col} (hc : Df c) (hd : Df d) :
    Dp fun x => Fit (c x) (d x) := by unfold Fit; df
theorem Fit.symm {c d : Col} (h : Fit c d) : Fit d c := ⟨h.1.symm, h.2.symm⟩
theorem Fit.irrefl {c d : Col} (e : c = d) : ¬ Fit c d := by
  subst e
  have k : ∀ a : N, a ≠ S a := fun a h => LT.irrefl a (show LE (S a) a from h ▸ LE.refl _)
  rintro ⟨_, h | h⟩ <;> exact k _ h

/-- Everything used later about the graph. -/
structure Graph where
  W : Type
  int : Int W
  j : ∀ i, T i → T (S ht)
  dj : ∀ i, LE i ht → Df (j i)
  j_inj : ∀ i, LE i ht → ∀ {a b}, j i a = j i b → a = b
  j_mono : ∀ i k, LE i k → LE k ht → ∀ s, ∃ t, j k t = j i s
  /-- the legitimate colours -/
  ok : Col → Prop
  dok : Dp ok
  ok_ray : ∀ c, ok c → LE c.1 ht
  ok_tip : ∀ i, LE i ht → ∀ s, ok (i, zero, j i s)
  tip_ok : ∀ i, LE i ht → ∀ α, ok (i, zero, α) → ∃ s, α = j i s
  a0 : T zero
  ok_high : ∀ i, LE i ht → ∀ h α, ok (i, S h, α) ↔ α = j zero a0
  col : W → Col
  dcol : Df col
  col_ok : ∀ w, ok (col w)
  birth : W → N
  dbirth : Df birth
  /-- the neighbours of earlier birth, as an indexed family -/
  nb : W → Pow (Q ht × W)
  dnb : Df nb
  nb_fun : ∀ w k x y, nb w (k, x) → nb w (k, y) → x = y
  nb_ok : ∀ w k x, nb w (k, x) → LT (birth x) (birth w) ∧ Fit (col w) (col x)
  lab : W → T (S ht)
  dlab : Df lab
  ix : W → T (S ht)
  dix : Df ix
  ix_inj : ∀ {v w}, ix v = ix w → v = w
  node : ∀ t c ξ (L : Pow (Q ht × W)), ok c → (∀ k x y, L (k, x) → L (k, y) → x = y) →
    (∀ k x, L (k, x) → LT (birth x) t ∧ Fit c (col x)) →
    ∃ w, birth w = t ∧ col w = c ∧ lab w = ξ ∧ nb w = L
  ext : ∀ v w, birth v = birth w → col v = col w → lab v = lab w → nb v = nb w → v = w

section build

private structure Pre where
  j : ∀ i, T i → T (S ht)
  dj : ∀ i, LE i ht → Df (j i)
  j_inj : ∀ i, LE i ht → ∀ {a b}, j i a = j i b → a = b
  j_mono : ∀ i k, LE i k → LE k ht → ∀ s, ∃ t, j k t = j i s
  j_eq : ∀ i s, j i s = inc i s
  cd : N × Col × T (S ht) × Pow (Q ht × T (S ht)) → T (S ht)
  dcd : Df cd
  cd_inj : ∀ {t c ξ L t' c' ξ' L'}, (∀ k a b, L (k, a) → L (k, b) → a = b) →
    (∀ k a b, L' (k, a) → L' (k, b) → a = b) →
    cd (t, c, ξ, L) = cd (t', c', ξ', L') → t = t' ∧ c = c' ∧ ξ = ξ' ∧ L = L'

private theorem pre : Nonempty (Pre) := by
  obtain ⟨f, hf, fi⟩ := family (RQ ht)
  let R := RT (S ht)
  have dp : Df fun p : T (S ht) × T (S ht) => R.pr p.1 p.2 := R.dpr
  have dn : Df R.nu := R.dnu
  obtain ⟨c0, dc0, ci, _⟩ := cls (k := ht) (.refl _)
  let F : Pow (Q ht × T (S ht)) → T (S ht) := fun L =>
    c0 (f ⟨fun p => ∃ x, L (p.1, x) ∧ p.2 = opn x, by have := Df.opn0 (k := ht); df⟩)
  have dF : Df F := by have := Df.opn0 (k := ht); dsimp only [F]; df
  have Fi : ∀ L L' : Pow (Q ht × T (S ht)), (∀ k a b, L (k, a) → L (k, b) → a = b) →
      (∀ k a b, L' (k, a) → L' (k, b) → a = b) → F L = F L' → L = L' := by
    intro L L' h h' e
    have e := fi _ _ (by
      rintro k _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact congrArg _ (h k x y hx hy)) (by
      rintro k _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact congrArg _ (h' k x y hx hy)) (ci e)
    have via : ∀ {A : Type} [Int A] {s t : Pow A}, s = t → ∀ x, s x ↔ t x := by
      rintro A _ s t rfl x; exact Iff.rfl
    refine Pow.ext fun ⟨k, x⟩ => ⟨fun l => ?_, fun l => ?_⟩
    · obtain ⟨y, hy, q⟩ := (via e (k, opn x)).mp ⟨x, l, rfl⟩; exact opn_inj (.refl _) q ▸ hy
    · obtain ⟨y, hy, q⟩ := (via e (k, opn x)).mpr ⟨x, l, rfl⟩; exact opn_inj (.refl _) q ▸ hy
  refine ⟨{
    j := inc, dj := fun i _ => dinc i, j_inj := fun i _ => inc_inj,
    j_mono := fun i k h _ => inc_mono h, j_eq := fun _ _ => rfl,
    cd := fun p => R.pr (R.nu p.1) (R.pr (R.pr (R.nu p.2.1.1) (R.pr (R.nu p.2.1.2.1) p.2.1.2.2))
      (R.pr p.2.2.1 (F p.2.2.2))), dcd := by df, cd_inj := ?_ }⟩
  intro t c ξ L t' c' ξ' L' hL hL' e
  obtain ⟨e1, e⟩ := R.pr_inj e
  obtain ⟨e2, e⟩ := R.pr_inj e
  obtain ⟨e3, e⟩ := R.pr_inj e
  obtain ⟨e4, e5⟩ := R.pr_inj e2
  obtain ⟨e6, e7⟩ := R.pr_inj e5
  exact ⟨R.nu_inj e1, Prod.ext (R.nu_inj e4) (Prod.ext (R.nu_inj e6) e7), e3, Fi _ _ hL hL' e⟩

theorem exists_graph : Nonempty (Graph) := by
  obtain ⟨P⟩ := pre
  let J := T (S ht)
  have dcd := P.dcd
  let a0 : T zero := (RT zero).nu zero
  let ok : Col → Prop := fun c => LE c.1 ht ∧
    ((c.2.1 = zero ∧ Lv c.1 c.2.2.1) ∨ (c.2.1 ≠ zero ∧ c.2.2 = P.j zero a0))
  have dv : Df fun a : T (S ht) => a.1 := T.dv
  have dok : Dp ok := by dsimp only [ok]; df
  -- a legitimate node over a set of earlier nodes
  let Fun : Pow (Q ht × J) → Prop := fun L => ∀ k a b, L (k, a) → L (k, b) → a = b
  have dFun : Dp Fun := by dsimp only [Fun]; df
  let Node : Pow J → J → N → Col → J → Pow (Q ht × J) → Prop := fun H x t c ξ L =>
    x = P.cd (t, c, ξ, L) ∧ ok c ∧ Fun L ∧ ∀ k y, L (k, y) → H y ∧
      ∃ t' c' ξ' L', y = P.cd (t', c', ξ', L') ∧ Fun L' ∧ LT t' t ∧ Fit c c'
  have dNode : Dp fun p : Pow J × J × N × Col × J × Pow (Q ht × J) =>
      Node p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by dsimp only [Node]; df
  let Good : J → Prop := fun x => ∀ H : Pow J, (∀ x t c ξ L, Node H x t c ξ L → H x) → H x
  have dGood : Dp Good := by dsimp only [Good, Node]; df
  let GH : Pow J := ⟨Good, dGood⟩
  have intro' : ∀ x t c ξ L, Node GH x t c ξ L → Good x := by
    intro x t c ξ L h H hH
    exact hH x t c ξ L ⟨h.1, h.2.1, h.2.2.1, fun k y l =>
      ⟨(h.2.2.2 k y l).1 H hH, (h.2.2.2 k y l).2⟩⟩
  have elim' : ∀ x, Good x → ∃ t c ξ L, Node GH x t c ξ L := by
    intro x h
    have k : Dp fun x : J => ∃ t c ξ L, Node GH x t c ξ L := by dsimp only [Node]; df
    refine h ⟨_, k⟩ fun x t c ξ L l => ⟨t, c, ξ, L, l.1, l.2.1, l.2.2.1, fun k y m => ?_⟩
    obtain ⟨⟨t', c', ξ', L', hn⟩, h2⟩ := l.2.2.2 k y m
    exact ⟨intro' _ _ _ _ _ hn, h2⟩
  let W : Type := {x : J // Good x}
  letI iW : Int W := Int.sub dGood
  have dw : Df fun w : W => w.1 := Df.val (h := dGood) (f := fun w : W => w) (Df.id' (A := W))
  choose t c ξ L hN using fun w : W => elim' w.1 w.2
  have uniq : ∀ (w : W) t' c' ξ' L', w.1 = P.cd (t', c', ξ', L') → Fun L' →
      t w = t' ∧ c w = c' ∧ ξ w = ξ' ∧ L w = L' := fun w t' c' ξ' L' h k =>
    P.cd_inj (hN w).2.2.1 k ((hN w).1.symm.trans h)
  have dt : Df t := by
    refine Df.of_graph (R := fun w x => ∃ c' ξ' L', w.1 = P.cd (x, c', ξ', L') ∧ Fun L') (by df) ?_
    exact fun w x => ⟨fun h => ⟨_, _, _, h ▸ (hN w).1, (hN w).2.2.1⟩,
      fun ⟨_, _, _, h, k⟩ => (uniq w _ _ _ _ h k).1⟩
  have dc : Df c := by
    refine Df.of_graph (R := fun w x => ∃ t' ξ' L', w.1 = P.cd (t', x, ξ', L') ∧ Fun L') (by df) ?_
    exact fun w x => ⟨fun h => ⟨_, _, _, h ▸ (hN w).1, (hN w).2.2.1⟩,
      fun ⟨_, _, _, h, k⟩ => (uniq w _ _ _ _ h k).2.1⟩
  have dξ : Df ξ := by
    refine Df.of_graph (R := fun w x => ∃ t' c' L', w.1 = P.cd (t', c', x, L') ∧ Fun L') (by df) ?_
    exact fun w x => ⟨fun h => ⟨_, _, _, h ▸ (hN w).1, (hN w).2.2.1⟩,
      fun ⟨_, _, _, h, k⟩ => (uniq w _ _ _ _ h k).2.2.1⟩
  have dL : Df L := by
    refine Df.of_graph (R := fun w x => ∃ t' c' ξ', w.1 = P.cd (t', c', ξ', x) ∧ Fun x) (by df) ?_
    exact fun w x => ⟨fun h => h ▸ ⟨_, _, _, (hN w).1, (hN w).2.2.1⟩,
      fun ⟨_, _, _, h, k⟩ => (uniq w _ _ _ _ h k).2.2.2⟩
  let nb : W → Pow (Q ht × W) := fun w => ⟨fun p => L w (p.1, p.2.1), by df⟩
  have ok_iff : ∀ i, LE i ht → ∀ h α, ok (i, h, α) ↔
      ((h = zero ∧ ∃ s, α = P.j i s) ∨ (h ≠ zero ∧ α = P.j zero a0)) := by
    intro i hi h α
    refine (and_iff_right hi).trans (or_congr (and_congr_right fun _ => ?_) Iff.rfl)
    exact ⟨fun l => ⟨⟨α.1, l⟩, (P.j_eq i ⟨α.1, l⟩).symm⟩, fun ⟨s, e⟩ => by
      change Lv i α.1; rw [e, P.j_eq]; exact s.2⟩
  refine ⟨{
    W := W, int := iW, j := P.j, dj := P.dj, j_inj := P.j_inj, j_mono := P.j_mono,
    ok := ok, dok := dok, ok_ray := fun c h => h.1,
    ok_tip := fun i hi s => (ok_iff i hi _ _).mpr (.inl ⟨rfl, s, rfl⟩),
    tip_ok := ?_, a0 := a0, ok_high := ?_,
    col := c, dcol := dc, col_ok := fun w => (hN w).2.1, birth := t, dbirth := dt,
    nb := nb, dnb := by dsimp only [nb]; df, nb_fun := ?_, nb_ok := ?_, lab := ξ, dlab := dξ,
    ix := fun w => w.1, dix := dw, ix_inj := Subtype.ext, node := ?_, ext := ?_ }⟩
  · intro i hi α h
    exact ((ok_iff i hi _ _).mp h).elim (fun k => k.2) fun k => absurd rfl k.1
  · intro i hi h α
    rw [ok_iff i hi]
    exact ⟨fun k => k.elim (fun k => absurd k.1 (S_ne _)) fun k => k.2, fun k => .inr ⟨S_ne _, k⟩⟩
  · exact fun w k x y h h' => Subtype.ext ((hN w).2.2.1 k _ _ h h')
  · intro w k x h
    obtain ⟨_, t', c', ξ', L', e, hf, h1, h2⟩ := (hN w).2.2.2 k _ h
    obtain ⟨rfl, rfl, _⟩ := uniq x _ _ _ _ e hf
    exact ⟨h1, h2⟩
  · intro t0 c0 ξ0 L0 h0 h1 h2
    let L1 : Pow (Q ht × J) := ⟨fun p => ∃ w : W, w.1 = p.2 ∧ L0 (p.1, w), by df⟩
    have f1 : Fun L1 := by
      rintro k _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩; exact congrArg _ (h1 k x y hx hy)
    have g : Good (P.cd (t0, c0, ξ0, L1)) := by
      refine intro' _ t0 c0 ξ0 L1 ⟨rfl, h0, f1, ?_⟩
      rintro k _ ⟨x, rfl, hx⟩
      exact ⟨x.2, _, _, _, _, (hN x).1, (hN x).2.2.1, h2 k x hx⟩
    obtain ⟨e1, e2, e3, e4⟩ := uniq ⟨_, g⟩ t0 c0 ξ0 L1 rfl f1
    refine ⟨⟨_, g⟩, e1, e2, e3, Pow.ext fun ⟨k, x⟩ => ?_⟩
    change L _ (k, x.1) ↔ _
    rw [e4]
    exact ⟨fun ⟨w, e, h⟩ => Subtype.ext e ▸ h, fun h => ⟨x, rfl, h⟩⟩
  · intro v w e1 e2 e3 e4
    have : L v = L w := Pow.ext fun ⟨k, y⟩ => by
      constructor
      · intro h
        have : nb v (k, ⟨y, ((hN v).2.2.2 k y h).1⟩) := h
        rw [e4] at this; exact this
      · intro h
        have : nb w (k, ⟨y, ((hN w).2.2.2 k y h).1⟩) := h
        rw [← e4] at this; exact this
    exact Subtype.ext (by rw [(hN v).1, (hN w).1, e1, e2, e3, this])
end build
end ExactMac.Internal.Uniform
