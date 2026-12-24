import ZFF.Site
import ZFF.Decision
/-!
Partial bit assignments, closure and displacement in the symmetric extension.
The row and column labels are predicates on L. A condition has domain of
size at most |L|, expressed by a covering enumeration with blanks.
-/
namespace ZFF.Force
variable {X L : Type}

abbrev K (L : Type) := L → Prop
abbrev Label (X L : Type) := X × K L
abbrev Coord (X L : Type) := X × K L × K L

structure Condition (X L : Type) where
  val : Coord X L → Option Bool
  small : ∃ e : L → Option (Coord X L), ∀ c b, val c = some b → ∃ i, e i = some c

theorem Condition.ext {p q : Condition X L} (h : ∀ c, p.val c = q.val c) : p = q := by
  have eq := funext h
  cases p
  cases q
  cases eq
  rfl

def blank (X L : Type) : Condition X L where
  val := fun _ => none
  small := ⟨fun _ => none, by intro _ _ h; contradiction⟩

instance : Site (Condition X L) where
  le p q := ∀ c b, q.val c = some b → p.val c = some b
  refl _ := fun _ _ h => h
  trans h k := fun c b eq => h c b (k c b eq)
  top := blank X L
  le_top _ := by intro _ _ h; contradiction

def Fits (p q : Condition X L) : Prop :=
  ∀ c b d, p.val c = some b → q.val c = some d → b = d

theorem fits_of_le {p q r : Condition X L} (h : r ≤ p) (k : r ≤ q) : Fits p q :=
  fun c b d a e => Option.some.inj ((h c b a).symm.trans (k c d e))

private theorem partial_choice {A B : Type} (R : A → B → Prop)
    (uniq : ∀ a b c, R a b → R a c → b = c) :
    ∃ e : A → Option B, ∀ a b, R a b ↔ e a = some b := by
  refine Classical.axiomOfChoice (β := fun _ : A => Option B) (r := fun a v => ∀ b, R a b ↔ v = some b) ?_
  intro a
  by_cases h : ∃ b, R a b
  · obtain ⟨b, hb⟩ := h
    refine ⟨some b, ?_⟩
    intro c
    exact ⟨fun hc => congrArg some (uniq a b c hb hc),
      fun eq => (Option.some.inj eq) ▸ hb⟩
  · refine ⟨none, ?_⟩
    intro c
    exact iff_of_false (fun hc => h ⟨c, hc⟩) (by intro he; contradiction)

theorem amalgamate (pair : L × L → L) (inj : Function.Injective pair)
    {I : Type} (f : I → Condition X L) (index : I → L) (hi : Function.Injective index)
    (h : ∀ i j, Fits (f i) (f j)) : ∃ p, ∀ i, p ≤ f i := by
  obtain ⟨e, he⟩ := Classical.axiomOfChoice (fun i => (f i).small)
  let cells := fun (c : Coord X L) (b : Bool) => ∃ i, (f i).val c = some b
  have un : ∀ c b d, cells c b → cells c d → b = d := by
    rintro c b d ⟨i, hb⟩ ⟨j, hd⟩
    exact h i j c b d hb hd
  obtain ⟨v, hv⟩ := partial_choice cells un
  let rows := fun (k : L) (c : Coord X L) =>
    ∃ i a, pair (index i, a) = k ∧ e i a = some c
  have ur : ∀ k c d, rows k c → rows k d → c = d := by
    rintro k c d ⟨i, a, hi', hc⟩ ⟨j, b, hj', hd⟩
    obtain ⟨ij, ab⟩ := Prod.mk.inj (inj (hi'.trans hj'.symm))
    have eq := hi ij
    subst j
    subst b
    exact Option.some.inj (hc.symm.trans hd)
  obtain ⟨l, hl⟩ := partial_choice rows ur
  have sz : ∀ c b, v c = some b → ∃ k, l k = some c := by
    intro c b hh
    obtain ⟨i, hi'⟩ := (hv c b).mpr hh
    obtain ⟨a, ha⟩ := he i c b hi'
    exact ⟨_, (hl _ c).mp ⟨i, a, rfl, ha⟩⟩
  exact ⟨⟨v, l, sz⟩, fun i c b hh => (hv c b).mp ⟨i, hh⟩⟩

theorem fits_common (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat) {p q : Condition X L}
    (h : Fits p q) : ∃ r, r ≤ p ∧ r ≤ q := by
  let f : Bool → Condition X L := fun b => if b then p else q
  let index : Bool → L := fun b => if b then nat 1 else nat 0
  have hi : Function.Injective index := by
    intro i j e
    cases i <;> cases j <;> first | rfl | exact False.elim (Nat.zero_ne_one (ni e)) |
      exact False.elim (Nat.zero_ne_one (ni e.symm))
  have good : ∀ i j, Fits (f i) (f j) := by
    intro i j
    cases i <;> cases j
    · exact fits_of_le (Site.refl q) (Site.refl q)
    · exact fun c b d hb hd => (h c d b hd hb).symm
    · exact h
    · exact fits_of_le (Site.refl p) (Site.refl p)
  obtain ⟨r, hr⟩ := amalgamate pair inj f index hi good
  exact ⟨r, hr true, hr false⟩

def labelPerm (τ : Perm X) (σ : X → Perm (K L)) : Perm (Label X L) where
  f a := (τ.f a.1, (σ a.1).f a.2)
  g a := (τ.g a.1, (σ (τ.g a.1)).g a.2)
  left a := by simp [τ.left, Perm.left]
  right a := by simp [τ.right, Perm.right]

def coordPerm (τ : Perm X) (σ : X → Perm (K L)) : Perm (Coord X L) where
  f a := (τ.f a.1, (σ a.1).f a.2.1, a.2.2)
  g a := (τ.g a.1, (σ (τ.g a.1)).g a.2.1, a.2.2)
  left a := by simp [τ.left, Perm.left]
  right a := by simp [τ.right, Perm.right]

def mapBits (f : Perm (Coord X L)) (p : Condition X L) : Condition X L where
  val c := p.val (f.g c)
  small := by
    obtain ⟨e, he⟩ := p.small
    refine ⟨fun i => (e i).map f.f, ?_⟩
    intro c b h
    obtain ⟨i, hi⟩ := he (f.g c) b h
    exact ⟨i, by simp [hi, f.right]⟩

def isoBits (τ : Perm X) (σ : X → Perm (K L)) : Iso (Condition X L) :=
  let r := coordPerm τ σ
  { f := mapBits r
    g := mapBits ⟨r.g, r.f, r.right, r.left⟩
    left := by
      intro p
      apply Condition.ext
      intro c
      exact congrArg p.val (r.left c)
    right := by
      intro p
      apply Condition.ext
      intro c
      exact congrArg p.val (r.right c)
    ord := by
      intro p q
      constructor
      · intro h c b he
        change ∀ c b, q.val (r.g c) = some b → p.val (r.g c) = some b at h
        have hc := h (r.f c) b
        rw [r.left] at hc
        exact hc he
      · intro h c b he
        exact h (r.g c) b he
    top := by apply Condition.ext; intro c; rfl }

theorem isoBits_val (τ : Perm X) (σ : X → Perm (K L)) (p : Condition X L)
    (c : Coord X L) :
    ((isoBits τ σ).f p).val ((coordPerm τ σ).f c) = p.val c :=
  congrArg p.val ((coordPerm τ σ).left c)

end ZFF.Force

namespace ZFF.Force
variable {L X : Type}

theorem bitsClosed (pair : L × L → L) (inj : Function.Injective pair) :
    ClosedSite (Condition X L) L := by
  intro I f index hi h
  apply amalgamate pair inj f index hi
  intro i j
  obtain ⟨r, hr, hr'⟩ := h i j
  exact fits_of_le hr hr'

/-- A fresh column works for all fibres and all rows at once. -/
theorem freshColumn (p : Condition X L) :
    ∃ k : K L, ∀ x i, p.val (x, i, k) = none := by
  obtain ⟨e, he⟩ := p.small
  let k := fun a => ¬ ∃ u v j, e a = some (u,v,j) ∧ j a
  refine ⟨k, ?_⟩
  intro x i
  cases h : p.val (x, i, k) with
  | none => rfl
  | some b =>
    obtain ⟨a, ha⟩ := he _ _ h
    have pos : k a := by
      rintro ⟨u,v,j,hj,hja⟩
      have hjk : j = k := (Prod.mk.inj (Prod.mk.inj (Option.some.inj (hj.symm.trans ha))).2).2
      exact hjk ▸ hja <| ⟨u,v,j,hj,hja⟩
    exact False.elim (pos ⟨x,i,k,ha,pos⟩)

/-- A condition specifying one coordinate and no other. -/
noncomputable def oneBit (l : L) (c : Coord X L) (b : Bool) : Condition X L := by
  classical
  refine ⟨fun d => if d = c then some b else none, fun _ => some c, ?_⟩
  intro d t h
  by_cases hd : d = c
  · exact ⟨l, by rw [hd]⟩
  · simp [hd] at h

theorem oneBit_iff (l : L) (c d : Coord X L) (b e : Bool) :
    (oneBit l c b).val d = some e ↔ d = c ∧ b = e := by
  classical
  by_cases h : d = c <;> simp [oneBit,h]

theorem oneBit_le (l : L) (c : Coord X L) (b : Bool) (p : Condition X L) :
    p ≤ oneBit l c b ↔ p.val c = some b := by
  constructor
  · exact fun h => h c b ((oneBit_iff l c c b b).mpr ⟨rfl, rfl⟩)
  · intro h d e he
    obtain ⟨rfl,rfl⟩ := (oneBit_iff l c d b e).mp he
    exact h

theorem isoBits_oneBit (τ : Perm X) (σ : X → Perm (K L)) (l : L)
    (c : Coord X L) (b : Bool) :
    (isoBits τ σ).f (oneBit l c b) = oneBit l ((coordPerm τ σ).f c) b := by
  classical
  apply Condition.ext
  intro d
  let f := coordPerm τ σ
  change (oneBit l c b).val (f.g d) = (oneBit l (f.f c) b).val d
  have hc : f.g d = c ↔ d = f.f c :=
    ⟨fun e => (f.right d).symm.trans (congrArg f.f e), fun e => e.symm ▸ f.left c⟩
  simp [oneBit,hc]

private def mask (pair : L × L → L) (l : L → K L) (k : L) : Prop :=
  ∃ a b, pair (a,b) = k ∧ (l a k ↔ l b k)

private theorem mask_at (pair : L × L → L) (inj : Function.Injective pair)
    (l : L → K L) (a b : L) :
    mask pair l (pair (a,b)) ↔ (l a (pair (a,b)) ↔ l b (pair (a,b))) := by
  constructor
  · rintro ⟨i,j,hij,hh⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj hij)
    exact hh
  · exact fun hh => ⟨a,b,rfl,hh⟩

private def toggle (s : K L) (v : K L) : K L := fun k => (s k ↔ ¬ v k)

private theorem toggle_twice (s v : K L) : toggle s (toggle s v) = v := by
  funext k
  by_cases h : s k <;> simp [toggle,h]

private theorem toggle_fresh (pair : L × L → L) (inj : Function.Injective pair)
    (l : L → K L) (a b : L) :
    toggle (mask pair l) (l a) ≠ l b := by
  intro e
  have eq := congrFun e (pair (a,b))
  by_cases ha : l a (pair (a,b)) <;> by_cases hb : l b (pair (a,b)) <;>
    simp [toggle,mask_at pair inj,ha,hb] at eq

/-- In a moved fibre flip exactly those coordinates where the corresponding
pair of old rows agree. No used row can land on any other used row. -/
theorem displace (pair : L × L → L) (inj : Function.Injective pair)
    (p : Condition X L) (τ : Perm X) :
    ∃ σ : X → Perm (K L), (∀ x, τ.f x = x → ∀ i, (σ x).f i = i) ∧
      Fits p ((isoBits τ σ).f p) := by
  classical
  obtain ⟨e, he⟩ := p.small
  let l : L → K L := fun i => match e i with
    | none => fun _ => False
    | some c => c.2.1
  have cover : ∀ x i d b, p.val (x, i, d) = some b → ∃ a, l a = i := by
    intro x i d b h
    obtain ⟨a, ha⟩ := he _ _ h
    exact ⟨a, by simp [l, ha]⟩
  let t := toggle (mask pair l)
  let σ := fun x => if τ.f x = x then
      (⟨id, id, fun _ => rfl, fun _ => rfl⟩ : Perm (K L))
    else ⟨t,t,toggle_twice (mask pair l),toggle_twice (mask pair l)⟩
  refine ⟨σ, ?_, ?_⟩
  · intro x h i
    simp [σ,h]
  intro c b d h1 h2
  let f := coordPerm τ σ
  obtain ⟨z, hz⟩ : ∃ z, f.f z = c := ⟨f.g c, f.right c⟩
  subst c
  rw [show f = coordPerm τ σ from rfl, isoBits_val] at h2
  obtain ⟨x,i,k⟩ := z
  change p.val (τ.f x,(σ x).f i,k) = some b at h1
  by_cases h : τ.f x = x
  · have hs : (σ x).f i = i := by simp [σ,h]
    rw [hs,h,h2] at h1
    exact (Option.some.inj h1).symm
  · obtain ⟨a, ha⟩ := cover _ _ _ _ h2
    obtain ⟨b', hb'⟩ := cover _ _ _ _ h1
    have hs : (σ x).f i = toggle (mask pair l) i := by simp [σ,h,t]
    exact False.elim ((toggle_fresh pair inj l a b') ((congrArg t ha).trans
      (hs.symm.trans hb'.symm)))

theorem displace_common (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat)
    (p : Condition X L) (τ : Perm X) :
    ∃ σ : X → Perm (K L), (∀ x, τ.f x = x → ∀ i, (σ x).f i = i) ∧
      ∃ r, r ≤ p ∧ r ≤ (isoBits τ σ).f p := by
  obtain ⟨σ, hs, h⟩ := displace pair inj p τ
  exact ⟨σ, hs, fits_common pair inj nat ni h⟩
end ZFF.Force

namespace ZFF.Force
variable {X L : Type}
theorem distinguish (pair : L × L → L) (inj : Function.Injective pair)
    (nat : Nat → L) (ni : Function.Injective nat) (p : Condition X L)
    (x y : Label X L) (hxy : x ≠ y) :
    ∃ q, q ≤ p ∧ ∃ β, q.val (x.1,x.2,β) = some true ∧ q.val (y.1,y.2,β) = some false := by
  obtain ⟨β, fresh⟩ := freshColumn p
  let c := (x.1,x.2,β)
  let d := (y.1,y.2,β)
  let l := nat 0
  let q := oneBit l c true
  let r := oneBit l d false
  have fp : Fits p q := by
    intro e b t hb ht
    obtain ⟨he,_⟩ := (oneBit_iff l c e true t).mp ht
    rw [he, fresh] at hb
    contradiction
  have fr : Fits p r := by
    intro e b t hb ht
    obtain ⟨he,_⟩ := (oneBit_iff l d e false t).mp ht
    rw [he, fresh] at hb
    contradiction
  have qr : Fits q r := by
    intro e b t hb ht
    obtain ⟨hc,_⟩ := (oneBit_iff l c e true b).mp hb
    obtain ⟨hd,_⟩ := (oneBit_iff l d e false t).mp ht
    exact False.elim (hxy (congrArg (fun u : Coord X L => (u.1,u.2.1)) (hc.symm.trans hd)))
  let family : Nat → Condition X L
    | 0 => p
    | 1 => q
    | _+2 => r
  have allfit : ∀ i j, Fits (family i) (family j) := by
    intro i j
    match i, j with
    | 0,0 => exact fits_of_le (Site.refl p) (Site.refl p)
    | 1,1 => exact fits_of_le (Site.refl q) (Site.refl q)
    | _+2,_+2 => exact fits_of_le (Site.refl r) (Site.refl r)
    | 0,1 => exact fp
    | 1,0 => exact fun e b t hb ht => (fp e t b ht hb).symm
    | 0,_+2 => exact fr
    | _+2,0 => exact fun e b t hb ht => (fr e t b ht hb).symm
    | 1,_+2 => exact qr
    | _+2,1 => exact fun e b t hb ht => (qr e t b ht hb).symm
  obtain ⟨s, hs⟩ := amalgamate pair inj family nat ni allfit
  exact ⟨s, hs 0, β, (oneBit_le l c true s).mp (hs 1), (oneBit_le l d false s).mp (hs 2)⟩

end ZFF.Force
