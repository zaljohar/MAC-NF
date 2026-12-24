import ZFF.Decision
import ZFF.Decisive

/-!
A small set of names can be closed under the witnesses needed for the
truth lemma, while simultaneously deciding which named point lies under
each member of a given name. The same condition handles all requirements.
-/
namespace ZFF.Force.BV
variable {P L : Type} [Site P] {A : Type 1} (B : BV P A)

theorem select {I X : Type} (cl : ClosedSite P L)
    (pair : L × L → L) (hi : Function.Injective pair)
    (nn : Nat → L) (hn : Function.Injective nn)
    (index : I → L) (inj : Function.Injective index)
    (seed : I → A) (f : X → A) (u : A)
    (hu : ∀ a p, B.mem a u p ↔ Dense p (fun r => ∃ x, B.eqv a (f x) r)) :
    ∃ (q : P) (C : A → Prop), (∀ i, C (seed i)) ∧ B.Good q C ∧
      ∀ a, C a → B.mem a u q → ∃ x, B.eqv a (f x) q := by
  obtain ⟨seed',hs⟩ := Scheduling.extendAnswers index inj (fun _ => u) seed
  obtain ⟨read,hr⟩ := Scheduling.extendAnswers nn hn (fun _ => 0) id
  let extra := fun (a : A) (p : P) =>
    (B.mem a u).neg p ∨ ∃ x, B.eqv a (f x) p
  let both := fun (i : L) (l : List A) (p : P) (y : A) =>
    B.task (read i) l p y ∧ extra (l.headD u) p
  have mono : ∀ n l p q y, q ≤ p → both n l p y → both n l q y := by
    rintro i l p q y h ⟨ht,he⟩
    refine ⟨B.task_mono h ht,?_⟩
    rcases he with ne|⟨x,hx⟩
    · exact .inl ((B.mem _ _).neg.mono h ne)
    · exact .inr ⟨x,(B.eqv _ _).mono h hx⟩
  have dense : ∀ i l p, ∃ q, q ≤ p ∧ ∃ y, both i l q y := by
    intro i l p
    obtain ⟨r,hp,y,hy⟩ := B.task_dense ⟨u⟩ (read i) l p
    obtain ⟨s,hr',h⟩ := (B.mem (l.headD u) u).decide r
    have sr := Site.trans hr' hp
    rcases h with m|ne
    · obtain ⟨q,hq,x,hx⟩ := (hu _ s).mp m s (Site.refl s)
      exact ⟨q, Site.trans hq sr, y, B.task_mono (Site.trans hq hr') hy, .inr ⟨x,hx⟩⟩
    · exact ⟨s, sr, y, B.task_mono hr' hy, .inl ne⟩
  obtain ⟨q,C,hseed,hclose⟩ := schedule cl pair hi nn hn seed' both mono dense
  refine ⟨q,C,?_,?_,?_⟩
  · intro i
    rw [← hs i]
    exact hseed _
  · intro n l hl
    obtain ⟨y,hy,h,_⟩ := hclose (nn n) l hl
    rw [hr n] at h
    exact ⟨y,hy,h⟩
  · intro a ha m
    obtain ⟨_,_,_,h⟩ := hclose (nn 0) [a] (by simpa using ha)
    exact h.resolve_left fun ne => ne q (Site.refl q) m

end ZFF.Force.BV
