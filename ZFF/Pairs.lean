import ZFF.Foundation

/-!
# Unordered pairs of hereditarily symmetric names

Point names are required to be separated at every forcing condition.
Membership in a pair of such names can then be read as a disjunction
of equalities of the original labels, even if the site is nontrivial.
-/
namespace ZFF.Force.System
variable {P : Type} [Site P] (S : System P) {X : Type}

theorem unordered_congr_at {a b c d : S.HS} {p : P}
    (ha : S.bv.eqv a c p) (hb : S.bv.eqv b d p) :
    S.bv.eqv (S.unordered a b) (S.unordered c d) p := by
  apply S.extensionality _ _ p (Site.le_top p)
  intro z
  have h := (S.bv.eqv_same (S.bv.refl p z) ha).or (S.bv.eqv_same (S.bv.refl p z) hb)
  have m (q : P) (qp : q ≤ p) := (S.mem_unordered a b z q).trans
    ((h q qp).trans (S.mem_unordered c d z q).symm)
  exact ⟨fun q qp => (m q qp).mp, fun q qp => (m q qp).mpr⟩

theorem unordered_congr {a b c d : S.HS} (ha : ∀ p, S.bv.eqv a c p)
    (hb : ∀ p, S.bv.eqv b d p) (p : P) :
    S.bv.eqv (S.unordered a b) (S.unordered c d) p :=
  S.unordered_congr_at (ha p) (hb p)

theorem unordered_swap (a b : S.HS) (p : P) :
    S.bv.eqv (S.unordered a b) (S.unordered b a) p := by
  apply S.extensionality _ _ p (Site.le_top p)
  intro z
  constructor <;> intro q _ h
  · apply (S.mem_unordered b a z q).mpr
    intro r rq
    obtain ⟨t,tr,e⟩ := (S.mem_unordered a b z q).mp h r rq
    exact ⟨t,tr,e.symm⟩
  · apply (S.mem_unordered a b z q).mpr
    intro r rq
    obtain ⟨t,tr,e⟩ := (S.mem_unordered b a z q).mp h r rq
    exact ⟨t,tr,e.symm⟩

theorem unordered_left (a b : S.HS) (p : P) : S.bv.mem a (S.unordered a b) p :=
  (S.mem_unordered a b a p).mpr fun q _ => ⟨q,Site.refl q,.inl (S.bv.refl q a)⟩

theorem unordered_right (a b : S.HS) (p : P) : S.bv.mem b (S.unordered a b) p :=
  (S.mem_unordered a b b p).mpr fun q _ => ⟨q,Site.refl q,.inr (S.bv.refl q b)⟩

theorem unordered_members (f : X → S.HS) (hi : ∀ x y p, S.bv.eqv (f x) (f y) p → x = y)
    (a b c : X) (p : P) :
    S.bv.mem (f c) (S.unordered (f a) (f b)) p ↔ c = a ∨ c = b := by
  constructor
  · intro h
    obtain ⟨q,_,e⟩ := (S.mem_unordered (f a) (f b) (f c) p).mp h p (Site.refl p)
    exact e.imp (hi c a q) (hi c b q)
  · rintro (rfl|rfl)
    · exact S.unordered_left _ _ p
    · exact S.unordered_right _ _ p

theorem unordered_eq (f : X → S.HS) (hi : ∀ x y p, S.bv.eqv (f x) (f y) p → x = y)
    (a b c d : X) (p : P) :
    S.bv.eqv (S.unordered (f a) (f b)) (S.unordered (f c) (f d)) p ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have e (x : X) : (x = a ∨ x = b) ↔ (x = c ∨ x = d) :=
      (S.unordered_members f hi a b x p).symm.trans
        ((S.bv.mem_same (S.bv.refl p (f x)) h).at_self.trans
          (S.unordered_members f hi c d x p))
    have ha := (e a).mp (.inl rfl)
    have hb := (e b).mp (.inr rfl)
    have hc := (e c).mpr (.inl rfl)
    have hd := (e d).mpr (.inr rfl)
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> grind
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact S.bv.refl _ _
    · exact S.unordered_swap _ _ p

end ZFF.Force.System
