import ExactMac.Uniform.Support

/-!
# Records

A name is a set of vertices indexed by numbers. A record consists of names,
all supported in one finite visible set, and a relation from these names to
a level of the tower. This replaces the finite partial functions on finite
lists in the manuscript: neither the names nor their number need be finite.
-/

namespace ExactMac.Internal.Uniform
variable [G : Gnd] [H : Twr] {Γ : Graph}
open Graph Act

section
variable {X : Type} [Int X] [Act Γ X]
noncomputable instance : Act Γ (Pow X) where
  act := push
  dact := by df
  comp h S := Pow.ext fun x => by
    constructor
    · rintro ⟨y, a, rfl⟩; exact ⟨_, ⟨y, a, rfl⟩, (Act.comp h y).symm⟩
    · rintro ⟨_, ⟨y, a, rfl⟩, rfl⟩; exact ⟨y, a, Act.comp h y⟩
  one h S := Pow.ext fun x =>
    ⟨fun ⟨y, a, e⟩ => by rw [Act.one h] at e; exact e ▸ a, fun a => ⟨x, a, Act.one h x⟩⟩
theorem pow_iff (g : Γ.Aut) (S : Pow X) (x : X) : (act g S) (act g x) ↔ S x := push_iff g S x
end

noncomputable instance : Act Γ Γ.W where
  act g := g.f
  dact := by df
  comp h := h
  one h := h
instance : Act Γ N := ⟨fun _ x => x, Df.id'.snd, fun _ _ => rfl, fun _ _ => rfl⟩
instance (a : N) : Act Γ (T a) := ⟨fun _ x => x, Df.id'.snd, fun _ _ => rfl, fun _ _ => rfl⟩

abbrev Name (Γ : Graph) := Pow (N × Γ.W)

theorem name_iff (g : Γ.Aut) (e : Name Γ) (i : N) (w : Γ.W) :
    (act g e) (i, g.f w) ↔ e (i, w) := pow_iff g e (i, w)

theorem name_agree {g h : Γ.Aut} {e : Name Γ} (k : ∀ i w, e (i, w) → g.f w = h.f w) :
    act g e = act h e := by
  refine Pow.ext fun ⟨i, y⟩ => ⟨?_, ?_⟩
  · rintro ⟨⟨i', w⟩, a, r⟩; exact ⟨(i', w), a, by rw [← r]; exact Prod.ext rfl (k _ _ a).symm⟩
  · rintro ⟨⟨i', w⟩, a, r⟩; exact ⟨(i', w), a, by rw [← r]; exact Prod.ext rfl (k _ _ a)⟩

/-- A visible region, closed under automorphisms. -/
structure Reg (Γ : Graph) where
  V : Pow Γ.W
  cl : Closed V

abbrev RawRec (Γ : Graph) (a : N) := Pow (Name Γ) × Pow (Name Γ × T a)

def IsRec {a : N} (V : Pow Γ.W) (r : RawRec Γ a) : Prop :=
  (∀ e i, r.2 (e, i) → r.1 e) ∧ ∃ L : Pow Γ.W, Finite L ∧ (∀ w, L w → V w) ∧
    ∀ e, r.1 e → ∀ i w, e (i, w) → L w
theorem dRec {a : N} (V : Pow Γ.W) : Dp (IsRec (Γ := Γ) (a := a) V) := by unfold IsRec; df

def Rec (a : N) (V : Reg Γ) : Type := {r : RawRec Γ a // IsRec V.V r}

namespace Rec
variable {a : N} {V : Reg Γ}
noncomputable instance : Int (Rec a V) := Int.sub (dRec V.V)
theorem dval {A : Type} [Int A] {f : A → Rec a V} (h : Df f) : Df fun x => (f x).1 :=
  Df.val (h := dRec V.V) h
theorem dinto {A : Type} [Int A] {f : A → Rec a V} (h : Df fun x => (f x).1) : Df f :=
  Df.into (h := dRec V.V) h

theorem act_ok (g : Γ.Aut) {r : RawRec Γ a} (h : IsRec V.V r) : IsRec V.V (act g r) := by
  obtain ⟨h1, L, fL, LV, hL⟩ := h
  refine ⟨?_, L.map g.f (by df), fL.map _, ?_, ?_⟩
  · rintro e i ⟨⟨e', i'⟩, h, r⟩
    exact ⟨e', h1 _ _ h, congrArg Prod.fst r⟩
  · rintro w ⟨v, h, rfl⟩; exact V.cl g v (LV v h)
  · rintro _ ⟨e, h, rfl⟩ i w ⟨⟨j, v⟩, k, r⟩
    exact ⟨v, hL e h j v k, congrArg Prod.snd r⟩

noncomputable instance : Act Γ (Rec a V) where
  act g r := ⟨act g r.1, act_ok g r.2⟩
  dact := dinto (Df.act Df.id'.fst (dval Df.id'.snd))
  comp h r := Subtype.ext (Act.comp h r.1)
  one h r := Subtype.ext (Act.one h r.1)

theorem raw_agree {g h : Γ.Aut} {r : RawRec Γ a} (h1 : ∀ e i, r.2 (e, i) → r.1 e)
    (k : ∀ e, r.1 e → act g e = act h e) : act g r = act h r := by
  refine Prod.ext (Pow.ext fun y => ?_) (Pow.ext fun y => ?_)
  · constructor
    · rintro ⟨e, a, r⟩; exact ⟨e, a, (k e a).symm.trans r⟩
    · rintro ⟨e, a, r⟩; exact ⟨e, a, (k e a).trans r⟩
  · constructor
    · rintro ⟨e, a, r⟩; exact ⟨e, a, by rw [← r]; exact Prod.ext (k _ (h1 _ _ a)).symm rfl⟩
    · rintro ⟨e, a, r⟩; exact ⟨e, a, by rw [← r]; exact Prod.ext (k _ (h1 _ _ a)) rfl⟩

/-- The common vertices of the names support a record. -/
theorem supp_of {r : Rec a V} {L : Pow Γ.W} (hL : ∀ e, r.1.1 e → ∀ i w, e (i, w) → L w)
    {g h : Γ.Aut} (k : ∀ w, L w → g.f w = h.f w) : act g r = act h r :=
  Subtype.ext (raw_agree r.2.1 fun e he => name_agree fun i w hw => k w (hL e he i w hw))

theorem one_aut : ∃ g : Γ.Aut, ∀ w, g.f w = w :=
  Aut.of Df.id' (k := fun w => w) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) fun _ _ => Iff.rfl

theorem cover : Cover (Rec a V) V.V := by
  intro r
  obtain ⟨L, fL, LV, hL⟩ := r.2.2
  refine ⟨L, fL, LV, fun g hg => ?_⟩
  obtain ⟨o, ho⟩ := one_aut (Γ := Γ)
  rw [supp_of hL (h := o) fun w hw => (hg w hw).trans (ho w).symm, Act.one ho]
end Rec

/-! ## Equivariant Cantor–Bernstein -/

section cb
variable {A B : Type} [Int A] [Int B] [Act Γ A] [Act Γ B]

def Reach (i : A → B) (j : B → A) (a : A) : Prop :=
  ∀ H : Pow A, (∀ a, (¬ ∃ b, j b = a) → H a) → (∀ a, H a → H (j (i a))) → H a

theorem cantor_bernstein {i : A → B} {j : B → A} (di : Df i) (dj : Df j)
    (hi : ∀ {a b}, i a = i b → a = b) (hj : ∀ {a b}, j a = j b → a = b)
    (ei : ∀ (g : Γ.Aut) a, i (act g a) = act g (i a))
    (ej : ∀ (g : Γ.Aut) b, j (act g b) = act g (j b)) :
    ∃ f : A → B, Df f ∧ (∀ {a b}, f a = f b → a = b) ∧ (∀ b, ∃ a, f a = b) ∧
      ∀ (g : Γ.Aut) a, f (act g a) = act g (f a) := by
  classical
  have dR : Dp (Reach i j) := by unfold Reach; df
  have r0 : ∀ a, (¬ ∃ b, j b = a) → Reach i j a := fun a h H k _ => k a h
  have r1 : ∀ a, Reach i j a → Reach i j (j (i a)) := fun a h H k l => l a (h H k l)
  have r2 : ∀ b, Reach i j (j b) → ∃ a, Reach i j a ∧ i a = b := by
    intro b h
    have := h ⟨fun x => ∀ b, j b = x → ∃ a, Reach i j a ∧ i a = b, by df⟩
      (fun a h b e => absurd ⟨b, e⟩ h) fun a h b e => ⟨a, ?_, (hj e).symm⟩
    · exact this b rfl
    · by_cases k : ∃ b, j b = a
      · obtain ⟨b', rfl⟩ := k
        obtain ⟨a', h1, h2⟩ := h b' rfl
        exact h2 ▸ r1 a' h1
      · exact r0 a k
  have rg : ∀ (g : Γ.Aut) a, Reach i j a → Reach i j (act g a) := by
    intro g a h
    refine h ⟨fun a => Reach i j (act g a), by df⟩ (fun a h => r0 _ ?_) fun a h => ?_
    · rintro ⟨b, e⟩
      obtain ⟨b', rfl⟩ := onto g b
      exact h ⟨b', inj g ((ej g b').symm.trans e)⟩
    · change Reach i j (act g (j (i a)))
      rw [← ej, ← ei]; exact r1 _ h
  have rg' : ∀ (g : Γ.Aut) a, Reach i j (act g a) → Reach i j a := by
    intro g a h
    obtain ⟨k, _, _, h1, _⟩ := Act.inv (X := A) g
    have := rg k _ h; rwa [h1] at this
  have tot : ∀ a, ∃ b, (Reach i j a ∧ i a = b) ∨ (¬ Reach i j a ∧ j b = a) := by
    intro a
    by_cases h : Reach i j a
    · exact ⟨_, .inl ⟨h, rfl⟩⟩
    · obtain ⟨b, e⟩ := by_contra fun k => h (r0 a k)
      exact ⟨b, .inr ⟨h, e⟩⟩
  choose f hf using tot
  have uq : ∀ a b, ((Reach i j a ∧ i a = b) ∨ (¬ Reach i j a ∧ j b = a)) → f a = b := by
    rintro a b (⟨h, e⟩ | ⟨h, e⟩) <;> rcases hf a with ⟨h', e'⟩ | ⟨h', e'⟩
    · exact e'.symm.trans e
    · exact absurd h h'
    · exact absurd h' h
    · exact hj (e'.trans e.symm)
  refine ⟨f, Df.of_graph (R := fun a b => (Reach i j a ∧ i a = b) ∨ (¬ Reach i j a ∧ j b = a))
    (by df) fun a b => ⟨fun h => h ▸ hf a, uq a b⟩, ?_, ?_, ?_⟩
  · intro a b e
    rcases hf a with ⟨h, k⟩ | ⟨h, k⟩ <;> rcases hf b with ⟨h', k'⟩ | ⟨h', k'⟩
    · exact hi (k.trans (e.trans k'.symm))
    · exact absurd (by rw [← k', ← e, ← k]; exact r1 a h) h'
    · exact absurd (by rw [← k, e, ← k']; exact r1 b h') h
    · rw [← k, ← k', e]
  · intro b
    by_cases h : Reach i j (j b)
    · obtain ⟨a, h, e⟩ := r2 b h; exact ⟨a, uq a b (.inl ⟨h, e⟩)⟩
    · exact ⟨j b, uq _ _ (.inr ⟨h, rfl⟩)⟩
  · intro g a
    refine uq _ _ ?_
    rcases hf a with ⟨h, k⟩ | ⟨h, k⟩
    · exact .inl ⟨rg g a h, by rw [ei, k]⟩
    · exact .inr ⟨fun l => h (rg' g a l), by rw [ej, k]⟩
end cb
end ExactMac.Internal.Uniform
