import ZFF.Incidence

/-!
A countable system of witness functions for pure membership, with parameters.
The witness functions are external to B. Closure ensures elementarity for the
submodel, including both first-order schemes and the graph comparison tests.
-/
namespace ZFF
universe u
variable {M : Type u}

def restricted (B : Base M) (A : M → Prop) : Base (Subtype A) :=
  ⟨fun x y => B.mem x.val y.val⟩

def Closed (f : Nat → List M → M) (A : M → Prop) : Prop :=
  ∀ n l, (∀ x ∈ l, A x) → A (f n l)

namespace Hull

/- A countable grammar. A slot in its environment can denote a free
variable, a parameter, or a bound variable. Only B.mem is a predicate. -/
inductive Expr where
  | mem (i j : Nat)
  | eq (i j : Nat)
  | neg (p : Expr)
  | and (p q : Expr)
  | ex (p : Expr)

def Expr.eval (B : Base M) (xs : List M) : Expr → Prop
  | .mem i j => ∃ x y, xs[i]? = some x ∧ xs[j]? = some y ∧ B.mem x y
  | .eq i j => xs[i]? = xs[j]?
  | .neg p => ¬ p.eval B xs
  | .and p q => p.eval B xs ∧ q.eval B xs
  | .ex p => ∃ x, p.eval B (x :: xs)

private def pack : Nat → Nat → Nat
  | 0, b => 2*b
  | a+1, b => 2 * pack a b + 1

private theorem pack_inj {a b c d : Nat} (h : pack a b = pack c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | zero => cases c <;> simp only [pack] at h <;> omega
  | succ a ih =>
    cases c with
    | zero => simp only [pack] at h; omega
    | succ c =>
      simp only [pack] at h
      have eq := ih (c := c) (by omega)
      omega

def Expr.code : Expr → Nat
  | .mem i j => 5 * pack i j
  | .eq i j => 5 * pack i j + 1
  | .neg p => 5 * p.code + 2
  | .and p q => 5 * pack p.code q.code + 3
  | .ex p => 5 * p.code + 4

theorem Expr.inj : Function.Injective Expr.code := by
  intro p q h
  induction p generalizing q with
  | mem i j =>
    cases q <;> simp only [code] at h <;> try omega
    rename_i k l
    obtain ⟨rfl,rfl⟩ := pack_inj (show pack i j = pack k l by omega)
    rfl
  | eq i j =>
    cases q <;> simp only [code] at h <;> try omega
    rename_i k l
    obtain ⟨rfl,rfl⟩ := pack_inj (show pack i j = pack k l by omega)
    rfl
  | neg p ih =>
    cases q <;> simp only [code] at h <;> try omega
    exact congrArg Expr.neg (ih (by omega))
  | ex p ih =>
    cases q <;> simp only [code] at h <;> try omega
    exact congrArg Expr.ex (ih (by omega))
  | and p r ih jh =>
    cases q <;> simp only [code] at h <;> try omega
    rename_i s t
    obtain ⟨e,f⟩ := pack_inj (show pack p.code r.code = pack s.code t.code by omega)
    rw [ih e, jh f]

variable {B : Base M} {A : M → Prop}

def TV (B : Base M) (A : M → Prop) : Prop :=
  ∀ (p : Expr) (l : List M), (∀ x ∈ l, A x) →
    (∃ x, p.eval B (x :: l)) → ∃ x, A x ∧ p.eval B (x :: l)

theorem existsTV (z : ZF B) :
    ∃ f : Nat → List M → M, ∀ A, Closed f A → TV B A := by
  letI : Nonempty M := ⟨z.empty.choose⟩
  let test (n : Nat) (l : List M) (x : M) :=
    ∃ p : Expr, p.code = n ∧ p.eval B (x :: l)
  let f (n : Nat) (l : List M) := Classical.epsilon (test n l)
  refine ⟨f, ?_⟩
  intro A h p l hl hex
  have ht : ∃ x, test p.code l x := by
    obtain ⟨x,hx⟩ := hex
    exact ⟨x,p,rfl,hx⟩
  obtain ⟨q,e,hq⟩ : test p.code l (f p.code l) := Classical.epsilon_spec ht
  exact ⟨_,h p.code l hl, Expr.inj e ▸ hq⟩

/- A representation is stable under every choice of slots, so the
parameters for two subformulas can simply be concatenated. -/
variable {D : Type u}

def Slot (v : D → List M) (t : D → M) : Prop :=
  ∃ i : Nat, ∀ d, (v d)[i]? = some (t d)

def Slots : (n : Nat) → (D → List M) → (D → Ctx M n) → Prop
  | 0, _, _ => True
  | n+1, v, r => Slot v (fun d => (r d).1) ∧ Slots n v (fun d => (r d).2)

def Coded (B : Base M) (A : M → Prop) (n : Nat) (p : Ctx M n → Prop) : Prop :=
  ∃ ps : List M, (∀ x ∈ ps, A x) ∧ ∀ (D : Type u) (v : D → List M) (r : D → Ctx M n),
    Slots n v r → (∀ x ∈ ps, Slot v (fun _ => x)) →
    ∃ e : Expr, ∀ d, p (r d) ↔ e.eval B (v d)

def top (v : D → List M) (d : M × D) := d.1 :: v d.2

theorem Slot.top {v : D → List M} {t : D → M} (h : Slot v t) :
    Slot (Hull.top v) (fun d => t d.2) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1, fun d => (List.getElem?_cons_succ).trans (hi d.2)⟩

theorem Slots.top {n : Nat} {v : D → List M} {r : D → Ctx M n} (h : Slots n v r) :
    Slots n (Hull.top v) (fun d => r d.2) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h.1.top, ih h.2⟩

variable {n : Nat} {p q : Ctx M n → Prop}

theorem Coded.and (hp : Coded B A n p) (hq : Coded B A n q) :
    Coded B A n (fun r => p r ∧ q r) := by
  obtain ⟨ps,hp,cp⟩ := hp
  obtain ⟨qs,hq,cq⟩ := hq
  refine ⟨ps ++ qs, fun x hx => (List.mem_append.mp hx).elim (hp x) (hq x), ?_⟩
  intro D v r hs hm
  obtain ⟨e,he⟩ := cp D v r hs (fun x hx => hm x (List.mem_append.mpr (.inl hx)))
  obtain ⟨d,hd⟩ := cq D v r hs (fun x hx => hm x (List.mem_append.mpr (.inr hx)))
  exact ⟨.and e d, fun x => and_congr (he x) (hd x)⟩

theorem Coded.neg (hp : Coded B A n p) :
    Coded B A n (fun r => ¬ p r) := by
  obtain ⟨ps,hp,cp⟩ := hp
  refine ⟨ps,hp,?_⟩
  intro D v r hs hm
  obtain ⟨e,he⟩ := cp D v r hs hm
  exact ⟨.neg e, fun x => not_congr (he x)⟩

theorem Coded.ex {p : M → Ctx M n → Prop}
    (hp : Coded B A (n+1) (fun r => p r.1 r.2)) :
    Coded B A n (fun r => ∃ x, p x r) := by
  obtain ⟨ps,hp,cp⟩ := hp
  refine ⟨ps,hp,?_⟩
  intro D v r hs hm
  obtain ⟨e,he⟩ := cp (M × D) (top v) (fun d => (d.1,r d.2))
    ⟨⟨0,fun d => rfl⟩, hs.top⟩ (fun x hx => (hm x hx).top)
  exact ⟨.ex e, fun d => exists_congr (fun x => he (x,d))⟩

def expand : (n : Nat) → Ctx (Subtype A) n → Ctx M n
  | 0, _ => PUnit.unit
  | n+1, r => (r.1.val, expand n r.2)

def env (ps : List M) : (n : Nat) → Ctx M n → List M
  | 0, _ => ps
  | n+1, r => r.1 :: env ps n r.2

theorem env_mem (ps : List M) (hp : ∀ x ∈ ps, A x) (n : Nat) (r : Ctx (Subtype A) n) :
    ∀ x ∈ env ps n (expand n r), A x := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    intro x hx
    rcases List.mem_cons.mp hx with e | h
    · exact e.symm ▸ r.1.property
    · exact ih r.2 x h

theorem env_slots (ps : List M) (n : Nat) (r : Ctx M n) :
    Slots (n+1) (fun x : M => x :: env ps n r) (fun x => (x,r)) ∧
    ∀ a ∈ ps, Slot (fun x : M => x :: env ps n r) (fun _ => a) := by
  suffices ∀ (l : List M) (v : M → List M),
      (∀ a ∈ l, Slot v (fun _ => a)) →
      l = env ps n r → Slots n v (fun _ => r) ∧ (∀ a ∈ ps, Slot v (fun _ => a)) by
    have k := this (env ps n r) (fun x => x :: env ps n r) (fun a ha => by
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
      exact ⟨i+1,fun _ => List.getElem?_cons_succ.trans hi⟩) rfl
    exact ⟨⟨⟨0,fun _ => rfl⟩,k.1⟩,k.2⟩
  induction n with
  | zero =>
    rintro l v h rfl
    exact ⟨trivial,h⟩
  | succ n ih =>
    rintro l v h rfl
    have k := ih r.2 _ v (fun a ha => h a (List.mem_cons.mpr (.inr ha))) rfl
    exact ⟨⟨h _ (List.mem_cons.mpr (.inl rfl)),k.1⟩,k.2⟩

theorem Coded.witness (h : TV B A) {p : M → Ctx M n → Prop}
    (hp : Coded B A (n+1) (fun r => p r.1 r.2)) (r : Ctx (Subtype A) n)
    (hex : ∃ x, p x (expand n r)) : ∃ x : Subtype A, p x.val (expand n r) := by
  obtain ⟨ps,hm,cp⟩ := hp
  obtain ⟨hs,hs'⟩ := env_slots ps n (expand n r)
  obtain ⟨e,he⟩ := cp M _ _ hs hs'
  obtain ⟨x,hx,h'⟩ := h e _ (env_mem ps hm n r) ((exists_congr he).mp hex)
  exact ⟨⟨x,hx⟩, (he x).mpr h'⟩

structure Arg (A : M → Prop) (n : Nat) (s : Ctx (Subtype A) n → Subtype A) (t : Ctx M n → M) : Prop where
  agree : ∀ r, (s r).val = t (expand n r)
  slots : ∃ ps : List M, (∀ x ∈ ps, A x) ∧ ∀ (D : Type u) (v : D → List M) (r : D → Ctx M n),
    Slots n v r → (∀ x ∈ ps, Slot v (fun _ => x)) → Slot v (fun d => t (r d))

namespace Arg
variable {s : Ctx (Subtype A) n → Subtype A} {t : Ctx M n → M}

theorem param (a : Subtype A) : Arg A n (fun _ => a) (fun _ => a.val) :=
  ⟨fun _ => rfl, [a.val], by simp [a.property], fun _ _ _ _ k => k _ (by simp)⟩

theorem here : Arg A (n+1) (fun r => r.1) (fun r => r.1) :=
  ⟨fun _ => rfl, [], by simp, fun _ _ _ h _ => h.1⟩

theorem up (h : Arg A n s t) : Arg A (n+1) (fun r => s r.2) (fun r => t r.2) := by
  obtain ⟨ps,hm,c⟩ := h.slots
  exact ⟨fun r => h.agree r.2,ps,hm,fun D v r hs h' => c D v _ hs.2 h'⟩

theorem v0 : Arg A (n+1) (fun r => r.1) (fun r => r.1) := here
theorem v1 : Arg A (n+2) (fun r => r.2.1) (fun r => r.2.1) := here.up
theorem v2 : Arg A (n+3) (fun r => r.2.2.1) (fun r => r.2.2.1) := here.up.up
theorem v3 : Arg A (n+4) (fun r => r.2.2.2.1) (fun r => r.2.2.2.1) := here.up.up.up

theorem lift (h : Term n s) : ∃ t, Term n t ∧ Arg A n s t := by
  induction h with
  | param a => exact ⟨_,.param a.val, .param a⟩
  | here => exact ⟨_, .here, .here⟩
  | up _ ih =>
    obtain ⟨t,ht,ha⟩ := ih
    exact ⟨_, .up ht, ha.up⟩
end Arg

structure Match (B : Base M) (A : M → Prop) (n : Nat)
    (s : Ctx (Subtype A) n → Prop) (p : Ctx M n → Prop) : Prop where
  agree : ∀ r, s r ↔ p (expand n r)
  coded : Coded B A n p

namespace Match
variable {s t : Ctx (Subtype A) n → Prop}
         {x y : Ctx (Subtype A) n → Subtype A} {a b : Ctx M n → M}

theorem mem (hx : Arg A n x a) (hy : Arg A n y b) :
    Match B A n (fun r => (restricted B A).mem (x r) (y r)) (fun r => B.mem (a r) (b r)) := by
  refine ⟨fun r => ?_,?_⟩
  · change B.mem (x r).val (y r).val ↔ _
    rw [hx.agree, hy.agree]
  obtain ⟨ps,hm,c⟩ := hx.slots
  obtain ⟨qs,hn,d⟩ := hy.slots
  refine ⟨ps ++ qs, fun z hz => (List.mem_append.mp hz).elim (hm z) (hn z), ?_⟩
  intro D v r hs hk
  obtain ⟨i,hi⟩ := c D v r hs (fun z hz => hk z (List.mem_append.mpr (.inl hz)))
  obtain ⟨j,hj⟩ := d D v r hs (fun z hz => hk z (List.mem_append.mpr (.inr hz)))
  exact ⟨.mem i j,fun u => by simp [Expr.eval, hi, hj]⟩

theorem eq (hx : Arg A n x a) (hy : Arg A n y b) :
    Match B A n (fun r => x r = y r) (fun r => a r = b r) := by
  refine ⟨fun r => ?_,?_⟩
  · rw [← hx.agree, ← hy.agree]
    exact ⟨fun h => congrArg Subtype.val h, Subtype.ext⟩
  obtain ⟨ps,hm,c⟩ := hx.slots
  obtain ⟨qs,hn,d⟩ := hy.slots
  refine ⟨ps ++ qs, fun z hz => (List.mem_append.mp hz).elim (hm z) (hn z), ?_⟩
  intro D v r hs hk
  obtain ⟨i,hi⟩ := c D v r hs (fun z hz => hk z (List.mem_append.mpr (.inl hz)))
  obtain ⟨j,hj⟩ := d D v r hs (fun z hz => hk z (List.mem_append.mpr (.inr hz)))
  exact ⟨.eq i j,fun u => by simp [Expr.eval, hi, hj]⟩

theorem neg (h : Match B A n s p) : Match B A n (fun r => ¬ s r) (fun r => ¬ p r) :=
  ⟨fun r => not_congr (h.agree r),h.coded.neg⟩

theorem and (h : Match B A n s p) (k : Match B A n t q) :
    Match B A n (fun r => s r ∧ t r) (fun r => p r ∧ q r) :=
  ⟨fun r => and_congr (h.agree r) (k.agree r),h.coded.and k.coded⟩

theorem change {s' : Ctx (Subtype A) n → Prop} {p' : Ctx M n → Prop}
    (h : Match B A n s p) (hs : ∀ r, s r ↔ s' r) (hp : ∀ r, p r ↔ p' r) :
    Match B A n s' p' :=
  (show s = s' from funext fun r => propext (hs r)) ▸
  (show p = p' from funext fun r => propext (hp r)) ▸ h

theorem or (h : Match B A n s p) (k : Match B A n t q) :
    Match B A n (fun r => s r ∨ t r) (fun r => p r ∨ q r) :=
  (h.neg.and k.neg).neg.change (fun _ => by simp only [Classical.not_and_iff_not_or_not, Classical.not_not])
    (fun _ => by simp only [Classical.not_and_iff_not_or_not, Classical.not_not])

theorem imp (h : Match B A n s p) (k : Match B A n t q) :
    Match B A n (fun r => s r → t r) (fun r => p r → q r) :=
  (h.and k.neg).neg.change (fun _ => by simp) (fun _ => by simp)

theorem iff (h : Match B A n s p) (k : Match B A n t q) :
    Match B A n (fun r => s r ↔ t r) (fun r => p r ↔ q r) :=
  ((h.imp k).and (k.imp h)).change (fun _ => ⟨fun u => ⟨u.1,u.2⟩,fun u => ⟨u.mp,u.mpr⟩⟩)
    (fun _ => ⟨fun u => ⟨u.1,u.2⟩,fun u => ⟨u.mp,u.mpr⟩⟩)

theorem ex (tv : TV B A) {s : Subtype A → Ctx (Subtype A) n → Prop} {p : M → Ctx M n → Prop}
    (h : Match B A (n+1) (fun r => s r.1 r.2) (fun r => p r.1 r.2)) :
    Match B A n (fun r => ∃ x, s x r) (fun r => ∃ x, p x r) := by
  refine ⟨fun r => ⟨?_,?_⟩,h.coded.ex⟩
  · rintro ⟨x,hx⟩
    exact ⟨x.val,(h.agree (x,r)).mp hx⟩
  · intro he
    obtain ⟨x,hx⟩ := h.coded.witness tv r he
    exact ⟨x,(h.agree (x,r)).mpr hx⟩

theorem all (tv : TV B A) {s : Subtype A → Ctx (Subtype A) n → Prop} {p : M → Ctx M n → Prop}
    (h : Match B A (n+1) (fun r => s r.1 r.2) (fun r => p r.1 r.2)) :
    Match B A n (fun r => ∀ x, s x r) (fun r => ∀ x, p x r) :=
  (ex tv (s := fun x r => ¬ s x r) (p := fun x r => ¬ p x r) h.neg).neg.change
    (fun _ => by simp) (fun _ => by simp)

theorem lift (tv : TV B A) (h : Pure (restricted B A) n s) :
    ∃ p, Pure B n p ∧ Match B A n s p := by
  induction h with
  | mem hx hy =>
    obtain ⟨_,ht,ha⟩ := Arg.lift hx
    obtain ⟨_,hu,hb⟩ := Arg.lift hy
    exact ⟨_, .mem ht hu, .mem ha hb⟩
  | eq hx hy =>
    obtain ⟨_,ht,ha⟩ := Arg.lift hx
    obtain ⟨_,hu,hb⟩ := Arg.lift hy
    exact ⟨_, .eq ht hu, .eq ha hb⟩
  | and _ _ ih jh =>
    obtain ⟨_,ht,ha⟩ := ih
    obtain ⟨_,hu,hb⟩ := jh
    exact ⟨_, .and ht hu, .and ha hb⟩
  | or _ _ ih jh =>
    obtain ⟨_,ht,ha⟩ := ih
    obtain ⟨_,hu,hb⟩ := jh
    exact ⟨_, .or ht hu, .or ha hb⟩
  | imp _ _ ih jh =>
    obtain ⟨_,ht,ha⟩ := ih
    obtain ⟨_,hu,hb⟩ := jh
    exact ⟨_, .imp ht hu, .imp ha hb⟩
  | iff _ _ ih jh =>
    obtain ⟨_,ht,ha⟩ := ih
    obtain ⟨_,hu,hb⟩ := jh
    exact ⟨_, .iff ht hu, .iff ha hb⟩
  | neg _ ih =>
    obtain ⟨_,ht,ha⟩ := ih
    exact ⟨_, .neg ht, .neg ha⟩
  | @ex n t _ ih =>
    obtain ⟨q,ht,ha⟩ := ih
    exact ⟨_, .ex (p := fun x r => q (x,r)) ht, .ex tv ha⟩
  | @all n t _ ih =>
    obtain ⟨q,ht,ha⟩ := ih
    exact ⟨_, .all (p := fun x r => q (x,r)) ht, .all tv ha⟩

theorem one {s : Ctx (Subtype A) 1 → Prop} {p : Ctx M 1 → Prop}
    (h : Match B A 1 s p) (hx : Arg A n x a) :
    Match B A n (fun r => s (x r,PUnit.unit)) (fun r => p (a r,PUnit.unit)) := by
  refine ⟨fun r => ?_,?_⟩
  · have he := h.agree (x r,PUnit.unit)
    simp only [expand, hx.agree] at he
    exact he
  obtain ⟨ps,hp,cp⟩ := h.coded
  obtain ⟨qs,hq,cq⟩ := hx.slots
  refine ⟨ps ++ qs, fun z hz => (List.mem_append.mp hz).elim (hp z) (hq z), ?_⟩
  intro D v r hs hm
  have u := cq D v r hs (fun z hz => hm z (List.mem_append.mpr (.inr hz)))
  exact cp D v (fun d => (a (r d),PUnit.unit)) ⟨u,trivial⟩
    (fun z hz => hm z (List.mem_append.mpr (.inl hz)))

theorem two {s : Ctx (Subtype A) 2 → Prop} {p : Ctx M 2 → Prop}
    (h : Match B A 2 s p) (hx : Arg A n x a) (hy : Arg A n y b) :
    Match B A n (fun r => s (y r,x r,PUnit.unit)) (fun r => p (b r,a r,PUnit.unit)) := by
  refine ⟨fun r => ?_,?_⟩
  · have he := h.agree (y r,x r,PUnit.unit)
    simp only [expand, hx.agree, hy.agree] at he
    exact he
  obtain ⟨ps,hp,cp⟩ := h.coded
  obtain ⟨qs,hq,cq⟩ := hx.slots
  obtain ⟨rs,hr,cr⟩ := hy.slots
  refine ⟨ps ++ (qs ++ rs), ?_, ?_⟩
  · intro z hz
    exact (List.mem_append.mp hz).elim (hp z)
      (fun u => (List.mem_append.mp u).elim (hq z) (hr z))
  intro D v r hs hm
  have u := cq D v r hs (fun z hz => hm z (List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hz)))))
  have w := cr D v r hs (fun z hz => hm z (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hz)))))
  exact cp D v (fun d => (b (r d),a (r d),PUnit.unit)) ⟨w,u,trivial⟩
    (fun z hz => hm z (List.mem_append.mpr (.inl hz)))

theorem pair {w : Ctx (Subtype A) n → Subtype A} {c : Ctx M n → M}
    (tv : TV B A) (hx : Arg A n x a) (hy : Arg A n y b) (hw : Arg A n w c) :
    Match B A n (fun r => Pair (restricted B A) (x r) (y r) (w r))
      (fun r => Pair B (a r) (b r) (c r)) :=
  .all tv (.iff (.mem .here hw.up) (.or (.eq .here hx.up) (.eq .here hy.up)))

theorem sub (tv : TV B A) (hx : Arg A n x a) (hy : Arg A n y b) :
    Match B A n (fun r => Sub (restricted B A) (x r) (y r))
      (fun r => Sub B (a r) (b r)) :=
  .all tv (.imp (.mem .here hx.up) (.mem .here hy.up))

theorem overlap (tv : TV B A) (hx : Arg A n x a) (hy : Arg A n y b) :
    Match B A n (fun r => Overlap (restricted B A) (x r) (y r))
      (fun r => Overlap B (a r) (b r)) :=
  .ex tv (.and (.mem .here hx.up) (.mem .here hy.up))

end Match

def Transfer (B : Base M) (A : M → Prop) (s p : Prop) : Prop :=
  Match B A 0 (fun _ => s) (fun _ => p)

theorem Transfer.iff {s p : Prop} (h : Transfer B A s p) : s ↔ p :=
  Match.agree h PUnit.unit

theorem edge (tv : TV B A) (R x y : Subtype A) :
    Edge (restricted B A) R x y ↔ Edge B R.val x.val y.val := by
  apply Transfer.iff (B := B) (A := A)
  exact Match.ex tv (.and (.mem .v0 (.param R))
    (.pair tv (.param x) (.param y) .v0))

theorem sub (tv : TV B A) (x y : Subtype A) :
    Sub (restricted B A) x y ↔ Sub B x.val y.val := by
  apply Transfer.iff (B := B) (A := A)
  exact Match.sub tv (.param x) (.param y)

/-- All parameters entering the schemas are lifted through the same
inclusion, including both occurrences of the graph of a replacement. -/
theorem zf (tv : TV B A) (z : ZF B) : ZF (restricted B A) where
  ext x y h := by
    apply Subtype.ext
    apply z.ext
    have m : Transfer B A (∀ w, (restricted B A).mem w x ↔ (restricted B A).mem w y)
        (∀ w, B.mem w x.val ↔ B.mem w y.val) :=
      Match.all tv (.iff (.mem .v0 (.param x)) (.mem .v0 (.param y)))
    exact m.iff.mp h
  empty := by
    have m : Transfer B A (∃ a, ∀ x, ¬ (restricted B A).mem x a)
        (∃ a, ∀ x, ¬ B.mem x a) :=
      Match.ex tv (.all tv (.neg (.mem .v0 .v1)))
    exact m.iff.mpr z.empty
  pair x y := by
    have m : Transfer B A (∃ p, Pair (restricted B A) x y p) (∃ p, Pair B x.val y.val p) :=
      Match.ex tv (.pair tv (.param x) (.param y) .v0)
    exact m.iff.mpr (z.pair _ _)
  union a := by
    have m : Transfer B A
        (∃ b, ∀ y, (restricted B A).mem y b ↔
          ∃ x, (restricted B A).mem x a ∧ (restricted B A).mem y x)
        (∃ b, ∀ y, B.mem y b ↔ ∃ x, B.mem x a.val ∧ B.mem y x) :=
      Match.ex tv (.all tv (.iff (.mem .v0 .v1)
        (.ex tv (.and (.mem .v0 (.param a)) (.mem .v1 .v0)))))
    exact m.iff.mpr (z.union _)
  power a := by
    have m : Transfer B A
        (∃ b, ∀ y, (restricted B A).mem y b ↔ Sub (restricted B A) y a)
        (∃ b, ∀ y, B.mem y b ↔ Sub B y a.val) :=
      Match.ex tv (.all tv (.iff (.mem .v0 .v1) (.sub tv .v0 (.param a))))
    exact m.iff.mpr (z.power _)
  infinity := by
    let C := restricted B A
    have m : Transfer B A
        (∃ i, (∃ e, C.mem e i ∧ ∀ x, ¬ C.mem x e) ∧
          ∀ x, C.mem x i → ∃ y, C.mem y i ∧ ∀ w, C.mem w y ↔ C.mem w x ∨ w = x)
        (∃ i, (∃ e, B.mem e i ∧ ∀ x, ¬ B.mem x e) ∧
          ∀ x, B.mem x i → ∃ y, B.mem y i ∧ ∀ w, B.mem w y ↔ B.mem w x ∨ w = x) :=
      Match.ex tv (.and (.ex tv (.and (.mem .v0 .v1) (.all tv (.neg (.mem .v0 .v1)))))
        (.all tv (.imp (.mem .v0 .v1) (.ex tv (.and (.mem .v0 .v2)
          (.all tv (.iff (.mem .v0 .v1) (.or (.mem .v0 .v2) (.eq .v0 .v2)))))))))
    exact m.iff.mpr z.infinity
  foundation a h := by
    have m : Transfer B A
        (∃ x, (restricted B A).mem x a ∧ ¬ Overlap (restricted B A) x a)
        (∃ x, B.mem x a.val ∧ ¬ Overlap B x a.val) :=
      Match.ex tv (.and (.mem .v0 (.param a)) (.neg (.overlap tv .v0 (.param a))))
    obtain ⟨y,hy⟩ := h
    exact m.iff.mpr (z.foundation _ ⟨y.val,hy⟩)
  sep a φ hφ := by
    obtain ⟨p,hp,h⟩ := Match.lift tv hφ
    let ψ (x : M) := p (x,PUnit.unit)
    have t : Pure B 1 (fun r => ψ r.1) := by
      have e : (fun r : Ctx M 1 => ψ r.1) = p := by
        funext r
        obtain ⟨x,u⟩ := r
        cases u
        rfl
      rw [e]
      exact hp
    have m : Transfer B A
        (∃ b, ∀ x, (restricted B A).mem x b ↔ (restricted B A).mem x a ∧ φ x)
        (∃ b, ∀ x, B.mem x b ↔ B.mem x a.val ∧ ψ x) :=
      Match.ex tv (.all tv (.iff (.mem .v0 .v1) (.and (.mem .v0 (.param a)) (h.one .v0))))
    exact m.iff.mpr (z.sep _ _ t)
  repl a φ hφ huniq := by
    obtain ⟨p,hp,h⟩ := Match.lift tv hφ
    let ψ (x y : M) := p (y,x,PUnit.unit)
    have t : Pure B 2 (fun r => ψ r.2.1 r.1) := by
      have e : (fun r : Ctx M 2 => ψ r.2.1 r.1) = p := by
        funext r
        obtain ⟨y,x,u⟩ := r
        cases u
        rfl
      rw [e]
      exact hp
    have k : Transfer B A
        (∀ x, (restricted B A).mem x a → ∃ y, φ x y ∧ ∀ w, φ x w → w = y)
        (∀ x, B.mem x a.val → ∃ y, ψ x y ∧ ∀ w, ψ x w → w = y) :=
      Match.all tv (.imp (.mem .v0 (.param a)) (.ex tv (.and (h.two .v1 .v0)
        (.all tv (.imp (h.two .v2 .v0) (.eq .v0 .v1))))))
    have m : Transfer B A
        (∃ b, ∀ y, (restricted B A).mem y b ↔ ∃ x, (restricted B A).mem x a ∧ φ x y)
        (∃ b, ∀ y, B.mem y b ↔ ∃ x, B.mem x a.val ∧ ψ x y) :=
      Match.ex tv (.all tv (.iff (.mem .v0 .v1)
        (.ex tv (.and (.mem .v0 (.param a)) (h.two .v0 .v1)))))
    exact m.iff.mpr (z.repl _ _ t (k.iff.mp huniq))

end Hull

/-- Every closed carrier is a pure ZF model. The graph test and the full
internal subset test agree on all elements of the resulting submodel. -/
theorem skolem {B : Base M} (z : ZF B) :
    ∃ f : Nat → List M → M, ∀ A : M → Prop, Closed f A →
      ZF (restricted B A) ∧
      (∀ R x y : Subtype A, Edge (restricted B A) R x y ↔ Edge B R.val x.val y.val) ∧
      (∀ x y : Subtype A, Sub (restricted B A) x y ↔ Sub B x.val y.val) := by
  obtain ⟨f,hf⟩ := Hull.existsTV z
  refine ⟨f,?_⟩
  intro A hc
  have tv := hf A hc
  exact ⟨Hull.zf tv z,Hull.edge tv,Hull.sub tv⟩

end ZFF
