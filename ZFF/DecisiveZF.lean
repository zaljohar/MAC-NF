import ZFF.BVZF

/-!
Transfer of Boolean-valued ZF to a quotient at a decisive condition.
A parameter of the quotient is lifted to any representative in the carrier.
The auxiliary formula code is used only to access the enumerated decisions
and witnesses. Neither a name for the carrier nor a global choice function
is added to the object language.
-/
namespace ZFF.Force.BV
namespace Transfer
open ZFF.Hull

variable {P : Type} [Site P] {A : Type 1} {B : BV P A} {C : A → Prop} {q : P}

private theorem truth_ext {s t : Truth P} (h : ∀ p, s p ↔ t p) : s = t := by
  obtain ⟨f,_,_⟩ := s
  obtain ⟨g,_,_⟩ := t
  have e : f = g := funext (fun p => propext (h p))
  cases e
  rfl

private theorem neg_ex (p : A → Truth P) :
    (Truth.ex (fun x => (p x).neg)).neg = Truth.all p := by
  apply truth_ext
  intro r
  constructor
  · intro h x
    apply (p x).reg
    intro s hs
    obtain ⟨t,ht,hp|hp⟩ := (p x).decide s
    · exact ⟨t,ht,hp⟩
    · exact False.elim (h t (Site.trans ht hs) (Truth.intro_ex x hp))
  · intro h s hs he
    obtain ⟨t,ht,x,hx⟩ := he s (Site.refl s)
    exact hx t (Site.refl t) ((p x).mono (Site.trans ht hs) (h x))

private theorem neg_and (p r : Truth P) :
    (p.and r.neg).neg = p.imp r := by
  apply truth_ext
  intro s
  constructor
  · intro h t ht hp
    apply r.reg
    intro u hu
    obtain ⟨v,hv,hr|hr⟩ := r.decide u
    · exact ⟨v,hv,hr⟩
    · exact False.elim (h v (Site.trans hv (Site.trans hu ht)) ⟨p.mono (Site.trans hv hu) hp,hr⟩)
  · intro h t ht he
    exact he.2 t (Site.refl t) (h t ht he.1)

private theorem de_morgan (p r : Truth P) :
    (p.neg.and r.neg).neg = p.or r := by
  apply truth_ext
  intro s
  constructor
  · intro h t ht
    obtain ⟨u,hu,hp|hp⟩ := p.decide t
    · exact ⟨u,hu,.inl hp⟩
    obtain ⟨v,hv,hr|hr⟩ := r.decide u
    · exact ⟨v,Site.trans hv hu,.inr hr⟩
    · exact False.elim (h v (Site.trans hv (Site.trans hu ht)) ⟨p.neg.mono hv hp,hr⟩)
  · intro h t ht he
    obtain ⟨u,hu,hp|hr⟩ := h t ht
    · exact he.1 u hu hp
    · exact he.2 u hu hr

def Coded (B : BV P A) (C : A → Prop) (n : Nat) (p : Ctx A n → Truth P) : Prop :=
  ∃ ps : List A, (∀ x ∈ ps, C x) ∧ ∀ (D : Type 1) (v : D → List A) (r : D → Ctx A n),
    Slots n v r → (∀ x ∈ ps, Slot v (fun _ => x)) →
    ∃ e : Hull.Expr, ∀ d, p (r d) = B.eval e (v d)

variable {n : Nat} {p t : Ctx A n → Truth P}

theorem Coded.and (hp : Coded B C n p) (ht : Coded B C n t) :
    Coded B C n (fun r => (p r).and (t r)) := by
  obtain ⟨ps,hp,cp⟩ := hp
  obtain ⟨qs,hq,cq⟩ := ht
  refine ⟨ps ++ qs, fun x hx => (List.mem_append.mp hx).elim (hp x) (hq x), ?_⟩
  intro D v r hs hm
  obtain ⟨e,he⟩ := cp D v r hs (fun x hx => hm x (List.mem_append.mpr (.inl hx)))
  obtain ⟨d,hd⟩ := cq D v r hs (fun x hx => hm x (List.mem_append.mpr (.inr hx)))
  exact ⟨.and e d, fun x => by simp only [he,hd,BV.eval]⟩

theorem Coded.neg (hp : Coded B C n p) :
    Coded B C n (fun r => (p r).neg) := by
  obtain ⟨ps,hp,cp⟩ := hp
  refine ⟨ps,hp,?_⟩
  intro D v r hs hm
  obtain ⟨e,he⟩ := cp D v r hs hm
  exact ⟨.neg e, fun x => congrArg Truth.neg (he x)⟩

theorem Coded.ex {p : A → Ctx A n → Truth P}
    (hp : Coded B C (n+1) (fun r => p r.1 r.2)) :
    Coded B C n (fun r => Truth.ex (fun x => p x r)) := by
  obtain ⟨ps,hp,cp⟩ := hp
  refine ⟨ps,hp,?_⟩
  intro D v r hs hm
  obtain ⟨e,he⟩ := cp (A × D) (Hull.top v) (fun d => (d.1,r d.2))
    ⟨⟨0,fun _ => rfl⟩, hs.top⟩ (fun x hx => (hm x hx).top)
  exact ⟨.ex e, fun d => congrArg Truth.ex (funext (fun x => he (x,d)))⟩

theorem Coded.witness (h : B.Good q C) {p : A → Ctx A n → Truth P}
    (hp : Coded B C (n+1) (fun r => p r.1 r.2)) (r : Ctx (Subtype C) n)
    (hex : Truth.ex (fun x => p x (expand n r)) q) :
    ∃ x : Subtype C, p x.val (expand n r) q := by
  obtain ⟨ps,hm,cp⟩ := hp
  obtain ⟨hs,hs'⟩ := env_slots ps n (expand n r)
  obtain ⟨e,he⟩ := cp A _ _ hs hs'
  have hh : (fun x => p x (expand n r)) = (fun x => B.eval e (x :: env ps n (expand n r))) :=
    funext he
  rw [hh] at hex
  obtain ⟨x,hx⟩ := h.witness e _ (env_mem ps hm n r) hex
  exact ⟨x,by rw [congrFun hh x.val]; exact hx⟩

theorem Coded.decide (h : B.Good q C) (hp : Coded B C n p) (r : Ctx (Subtype C) n) :
    p (expand n r) q ∨ (p (expand n r)).neg q := by
  obtain ⟨ps,hm,cp⟩ := hp
  let l := env ps n (expand n r)
  have slot (a : A) (ha : a ∈ l) : Slot (fun _ : PUnit.{2} => l) (fun _ => a) := by
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ha
    exact ⟨i,fun _ => hi⟩
  have slots : ∀ (k : Nat) (d : Ctx A k), (∀ x ∈ env ps k d, x ∈ l) →
      Slots k (fun _ : PUnit.{2} => l) (fun _ => d) ∧ (∀ x ∈ ps, x ∈ l) := by
    intro k
    induction k with
    | zero => exact fun _ m => ⟨trivial,m⟩
    | succ k ih =>
      intro d m
      obtain ⟨u,v⟩ := ih d.2 (fun x hx => m x (List.mem_cons.mpr (.inr hx)))
      exact ⟨⟨slot _ (m _ (List.mem_cons.mpr (.inl rfl))),u⟩,v⟩
  obtain ⟨u,v⟩ := slots n (expand n r) (fun _ hx => hx)
  obtain ⟨e,he⟩ := cp _ _ _ u (fun a ha => slot a (v a ha))
  rw [he PUnit.unit]
  exact h.decide e _ (env_mem ps hm n r)

def project (B : BV P A) (q : P) (C : A → Prop) :
    (n : Nat) → Ctx (Subtype C) n → Ctx (B.Model q C) n
  | 0, _ => PUnit.unit
  | n+1,r => (B.mk q C r.1, project B q C n r.2)

structure Arg (B : BV P A) (q : P) (C : A → Prop) (n : Nat)
    (s : Ctx (B.Model q C) n → B.Model q C) (t : Ctx A n → A) : Prop where
  agree : ∀ r, ∃ x : Subtype C, s (project B q C n r) = B.mk q C x ∧ t (expand n r) = x.val
  slots : ∃ ps : List A, (∀ x ∈ ps, C x) ∧ ∀ (D : Type 1) (v : D → List A) (r : D → Ctx A n),
    Slots n v r → (∀ x ∈ ps, Slot v (fun _ => x)) → Slot v (fun d => t (r d))

namespace Arg
variable {s : Ctx (B.Model q C) n → B.Model q C} {t : Ctx A n → A}

theorem param (a : Subtype C) : Arg B q C n (fun _ => B.mk q C a) (fun _ => a.val) :=
  ⟨fun _ => ⟨a,rfl,rfl⟩, [a.val], by simp [a.property], fun _ _ _ _ k => k _ (by simp)⟩

theorem here : Arg B q C (n+1) (fun r => r.1) (fun r => r.1) :=
  ⟨fun r => ⟨r.1,rfl,rfl⟩, [], by simp, fun _ _ _ h _ => h.1⟩

theorem up (h : Arg B q C n s t) : Arg B q C (n+1) (fun r => s r.2) (fun r => t r.2) := by
  obtain ⟨ps,hm,c⟩ := h.slots
  exact ⟨fun r => h.agree r.2,ps,hm,fun D v r hs h' => c D v _ hs.2 h'⟩

theorem v0 : Arg B q C (n+1) (fun r => r.1) (fun r => r.1) := here
theorem v1 : Arg B q C (n+2) (fun r => r.2.1) (fun r => r.2.1) := here.up
theorem v2 : Arg B q C (n+3) (fun r => r.2.2.1) (fun r => r.2.2.1) := here.up.up

theorem lift (h : Term n s) : ∃ t, Term n t ∧ Arg B q C n s t := by
  induction h with
  | param a =>
    obtain ⟨x,rfl⟩ := B.mk_surj q C a
    exact ⟨_,.param x.val, .param x⟩
  | here => exact ⟨_, .here, .here⟩
  | up _ ih =>
    obtain ⟨t,ht,ha⟩ := ih
    exact ⟨_, .up ht, ha.up⟩
end Arg

structure Match (B : BV P A) (q : P) (C : A → Prop) (n : Nat)
    (s : Ctx (B.Model q C) n → Prop) (p : Ctx A n → Truth P) : Prop where
  agree : B.Good q C → ∀ r, s (project B q C n r) ↔ p (expand n r) q
  coded : Coded B C n p

namespace Match
variable {s u : Ctx (B.Model q C) n → Prop}
         {x y : Ctx (B.Model q C) n → B.Model q C} {a b : Ctx A n → A}

theorem mem (hx : Arg B q C n x a) (hy : Arg B q C n y b) :
    Match B q C n (fun r => (B.base q C).mem (x r) (y r)) (fun r => B.mem (a r) (b r)) := by
  refine ⟨fun _ r => ?_,?_⟩
  · obtain ⟨v,hv,hv'⟩ := hx.agree r
    obtain ⟨w,hw,hw'⟩ := hy.agree r
    simp only [hv,hv',hw,hw',mem_mk]
  obtain ⟨ps,hm,c⟩ := hx.slots
  obtain ⟨qs,hn,d⟩ := hy.slots
  refine ⟨ps ++ qs, fun z hz => (List.mem_append.mp hz).elim (hm z) (hn z), ?_⟩
  intro D v r hs hk
  obtain ⟨i,hi⟩ := c D v r hs (fun z hz => hk z (List.mem_append.mpr (.inl hz)))
  obtain ⟨j,hj⟩ := d D v r hs (fun z hz => hk z (List.mem_append.mpr (.inr hz)))
  exact ⟨.mem i j,fun d => by simp only [BV.eval, hi, hj]⟩

theorem eq (hx : Arg B q C n x a) (hy : Arg B q C n y b) :
    Match B q C n (fun r => x r = y r) (fun r => B.eqv (a r) (b r)) := by
  refine ⟨fun _ r => ?_,?_⟩
  · obtain ⟨v,hv,hv'⟩ := hx.agree r
    obtain ⟨w,hw,hw'⟩ := hy.agree r
    simp only [hv,hv',hw,hw',eq_mk]
  obtain ⟨ps,hm,c⟩ := hx.slots
  obtain ⟨qs,hn,d⟩ := hy.slots
  refine ⟨ps ++ qs, fun z hz => (List.mem_append.mp hz).elim (hm z) (hn z), ?_⟩
  intro D v r hs hk
  obtain ⟨i,hi⟩ := c D v r hs (fun z hz => hk z (List.mem_append.mpr (.inl hz)))
  obtain ⟨j,hj⟩ := d D v r hs (fun z hz => hk z (List.mem_append.mpr (.inr hz)))
  exact ⟨.eq i j,fun d => by simp only [BV.eval, hi, hj]⟩

theorem neg (h : Match B q C n s p) :
    Match B q C n (fun r => ¬ s r) (fun r => (p r).neg) := by
  refine ⟨fun g r => ?_,h.coded.neg⟩
  refine (not_congr (h.agree g r)).trans ?_
  exact ⟨fun hn => (h.coded.decide g r).resolve_left hn,fun ht he => ht q (Site.refl q) he⟩

theorem and (h : Match B q C n s p) (k : Match B q C n u t) :
    Match B q C n (fun r => s r ∧ u r) (fun r => (p r).and (t r)) :=
  ⟨fun g r => and_congr (h.agree g r) (k.agree g r),h.coded.and k.coded⟩

theorem change {s' : Ctx (B.Model q C) n → Prop} {p' : Ctx A n → Truth P}
    (h : Match B q C n s p) (hs : ∀ r, s r ↔ s' r) (hp : ∀ r, p r = p' r) :
    Match B q C n s' p' :=
  (show s = s' from funext fun r => propext (hs r)) ▸
  (show p = p' from funext hp) ▸ h

theorem or (h : Match B q C n s p) (k : Match B q C n u t) :
    Match B q C n (fun r => s r ∨ u r) (fun r => (p r).or (t r)) :=
  (h.neg.and k.neg).neg.change
    (fun _ => by simp only [Classical.not_and_iff_not_or_not,Classical.not_not])
    (fun _ => de_morgan _ _)

theorem imp (h : Match B q C n s p) (k : Match B q C n u t) :
    Match B q C n (fun r => s r → u r) (fun r => (p r).imp (t r)) :=
  (h.and k.neg).neg.change (fun _ => by simp) (fun _ => neg_and _ _)

theorem iff (h : Match B q C n s p) (k : Match B q C n u t) :
    Match B q C n (fun r => s r ↔ u r) (fun r => (p r).iff (t r)) :=
  ((h.imp k).and (k.imp h)).change (fun _ => ⟨fun e => ⟨e.1,e.2⟩,fun e => ⟨e.mp,e.mpr⟩⟩)
    (fun _ => rfl)

theorem ex {s : B.Model q C → Ctx (B.Model q C) n → Prop} {p : A → Ctx A n → Truth P}
    (h : Match B q C (n+1) (fun r => s r.1 r.2) (fun r => p r.1 r.2)) :
    Match B q C n (fun r => ∃ x, s x r) (fun r => Truth.ex (fun x => p x r)) := by
  refine ⟨fun g r => ⟨?_,?_⟩,h.coded.ex⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := B.mk_surj q C x
    exact Truth.intro_ex v.val ((h.agree g (v,r)).mp hx)
  · intro he
    obtain ⟨x,hx⟩ := h.coded.witness g r he
    exact ⟨B.mk q C x,(h.agree g (x,r)).mpr hx⟩

theorem all {s : B.Model q C → Ctx (B.Model q C) n → Prop} {p : A → Ctx A n → Truth P}
    (h : Match B q C (n+1) (fun r => s r.1 r.2) (fun r => p r.1 r.2)) :
    Match B q C n (fun r => ∀ x, s x r) (fun r => Truth.all (fun x => p x r)) :=
  (ex (s := fun x r => ¬ s x r) (p := fun x r => (p x r).neg) h.neg).neg.change
    (fun _ => by simp) (fun _ => neg_ex _)

theorem lift (h : ZFF.Pure (B.base q C) n s) :
    ∃ p, Pure B n p ∧ Match B q C n s p := by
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
    obtain ⟨u,ht,ha⟩ := ih
    exact ⟨_, .ex (p := fun x r => u (x,r)) ht, .ex ha⟩
  | @all n t _ ih =>
    obtain ⟨u,ht,ha⟩ := ih
    exact ⟨_, .all (p := fun x r => u (x,r)) ht, .all ha⟩


theorem one {s : Ctx (B.Model q C) 1 → Prop} {p : Ctx A 1 → Truth P}
    (h : Match B q C 1 s p) (hx : Arg B q C n x a) :
    Match B q C n (fun r => s (x r,PUnit.unit)) (fun r => p (a r,PUnit.unit)) := by
  refine ⟨fun g r => ?_,?_⟩
  · obtain ⟨v,hv,hv'⟩ := hx.agree r
    simp only [hv,hv']
    exact h.agree g (v,PUnit.unit)
  obtain ⟨ps,hp,cp⟩ := h.coded
  obtain ⟨qs,hq,cq⟩ := hx.slots
  refine ⟨ps ++ qs, fun z hz => (List.mem_append.mp hz).elim (hp z) (hq z), ?_⟩
  intro D v r hs hm
  have u := cq D v r hs (fun z hz => hm z (List.mem_append.mpr (.inr hz)))
  exact cp D v (fun d => (a (r d),PUnit.unit)) ⟨u,trivial⟩
    (fun z hz => hm z (List.mem_append.mpr (.inl hz)))

theorem two {s : Ctx (B.Model q C) 2 → Prop} {p : Ctx A 2 → Truth P}
    (h : Match B q C 2 s p) (hx : Arg B q C n x a) (hy : Arg B q C n y b) :
    Match B q C n (fun r => s (y r,x r,PUnit.unit)) (fun r => p (b r,a r,PUnit.unit)) := by
  refine ⟨fun g r => ?_,?_⟩
  · obtain ⟨v,hv,hv'⟩ := hx.agree r
    obtain ⟨w,hw,hw'⟩ := hy.agree r
    simp only [hv,hv',hw,hw']
    exact h.agree g (w,v,PUnit.unit)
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

theorem pair {w : Ctx (B.Model q C) n → B.Model q C} {c : Ctx A n → A}
    (hx : Arg B q C n x a) (hy : Arg B q C n y b) (hw : Arg B q C n w c) :
    Match B q C n (fun r => Pair (B.base q C) (x r) (y r) (w r))
      (fun r => B.pair (a r) (b r) (c r)) :=
  .all (.iff (.mem .here hw.up) (.or (.eq .here hx.up) (.eq .here hy.up)))

theorem sub (hx : Arg B q C n x a) (hy : Arg B q C n y b) :
    Match B q C n (fun r => Sub (B.base q C) (x r) (y r))
      (fun r => B.sub (a r) (b r)) :=
  .all (.imp (.mem .here hx.up) (.mem .here hy.up))

theorem overlap (hx : Arg B q C n x a) (hy : Arg B q C n y b) :
    Match B q C n (fun r => Overlap (B.base q C) (x r) (y r))
      (fun r => B.overlap (a r) (b r)) :=
  .ex (.and (.mem .here hx.up) (.mem .here hy.up))

end Match

abbrev Sentence (B : BV P A) (q : P) (C : A → Prop) (s : Prop) (p : Truth P) : Prop :=
  Match B q C 0 (fun _ => s) (fun _ => p)

theorem Sentence.iff (g : B.Good q C) {s : Prop} {p : Truth P}
    (h : Sentence B q C s p) : s ↔ p q := h.agree g PUnit.unit

theorem Sentence.atTop (g : B.Good q C) {s : Prop} {p : Truth P}
    (h : Sentence B q C s p) (hp : p Site.top) : s :=
  (Sentence.iff g h).mpr (p.mono (Site.le_top q) hp)

end Transfer

namespace Good
open Transfer
variable {P : Type} [Site P] {A : Type 1} {B : BV P A} {C : A → Prop} {q : P}
  (g : B.Good q C)
include g

theorem sub_mk (a b : Subtype C) :
    Sub (B.base q C) (B.mk q C a) (B.mk q C b) ↔ B.sub a.val b.val q :=
  Sentence.iff g (.sub (.param a) (.param b))

theorem pair_mk (a b x : Subtype C) :
    Pair (B.base q C) (B.mk q C a) (B.mk q C b) (B.mk q C x) ↔ B.pair a.val b.val x.val q :=
  Sentence.iff g (.pair (.param a) (.param b) (.param x))

theorem edge_mk (r a b : Subtype C) :
    Edge (B.base q C) (B.mk q C r) (B.mk q C a) (B.mk q C b) ↔
      (Truth.ex fun p => (B.mem p r.val).and (B.pair a.val b.val p)) q :=
  Sentence.iff g (.ex (.and (.mem .v0 (.param r)) (.pair (.param a) (.param b) .v0)))

/-- Every decisive quotient of a Boolean model of pure ZF satisfies
all the standard instances of both pure schemata. -/
theorem zf (z : B.ZF) : ZFF.ZF (B.base q C) where
  ext x y h := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    obtain ⟨b,rfl⟩ := B.mk_surj q C y
    refine (B.eq_mk _ _ _ _).mpr (z.ext _ _ q (Site.le_top q) ?_)
    exact (Sentence.iff g (.all (.iff (.mem .v0 (.param a)) (.mem .v0 (.param b))))).mp h
  empty := by
    refine Sentence.atTop g ?_ z.empty
    exact .ex (.all (.neg (.mem .v0 .v1)))
  pair x y := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    obtain ⟨b,rfl⟩ := B.mk_surj q C y
    refine Sentence.atTop g ?_ (z.pair a.val b.val)
    exact .ex (.pair (.param a) (.param b) .v0)
  union x := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    refine Sentence.atTop g ?_ (z.union a.val)
    exact .ex (.all (.iff (.mem .v0 .v1) (.ex (.and (.mem .v0 (.param a)) (.mem .v1 .v0)))))
  power x := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    refine Sentence.atTop g ?_ (z.power a.val)
    exact .ex (.all (.iff (.mem .v0 .v1) (.sub .v0 (.param a))))
  infinity := by
    refine Sentence.atTop g ?_ z.infinity
    exact .ex (.and (.ex (.and (.mem .v0 .v1) (.all (.neg (.mem .v0 .v1)))))
        (.all (.imp (.mem .v0 .v1) (.ex (.and (.mem .v0 .v2)
          (.all (.iff (.mem .v0 .v1) (.or (.mem .v0 .v2) (.eq .v0 .v2)))))))))
  foundation x h := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    revert h
    refine Sentence.atTop g ?_ (z.foundation a.val)
    exact .imp (.ex (.mem .v0 (.param a)))
      (.ex (.and (.mem .v0 (.param a)) (.neg (.overlap .v0 (.param a)))))
  sep x φ hφ := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    obtain ⟨p,hp,h⟩ := Match.lift hφ
    let ψ (x : A) := p (x,PUnit.unit)
    have t : B.Pure 1 (fun r => ψ r.1) := by
      have e : (fun r : Ctx A 1 => ψ r.1) = p := by
        funext r
        obtain ⟨y,u⟩ := r
        cases u
        rfl
      rw [e]
      exact hp
    refine Sentence.atTop g ?_ (z.sep a.val ψ t)
    exact .ex (.all (.iff (.mem .v0 .v1) (.and (.mem .v0 (.param a)) (h.one .v0))))
  repl x φ hφ huniq := by
    obtain ⟨a,rfl⟩ := B.mk_surj q C x
    obtain ⟨p,hp,h⟩ := Match.lift hφ
    let ψ (x y : A) := p (y,x,PUnit.unit)
    have t : B.Pure 2 (fun r => ψ r.2.1 r.1) := by
      have e : (fun r : Ctx A 2 => ψ r.2.1 r.1) = p := by
        funext r
        obtain ⟨y,x,u⟩ := r
        cases u
        rfl
      rw [e]
      exact hp
    revert huniq
    refine Sentence.atTop g ?_ (z.repl a.val ψ t)
    exact .imp (.all (.imp (.mem .v0 (.param a)) (.ex (.and (h.two .v1 .v0)
        (.all (.imp (h.two .v2 .v0) (.eq .v0 .v1)))))))
      (.ex (.all (.iff (.mem .v0 .v1)
        (.ex (.and (.mem .v0 (.param a)) (h.two .v0 .v1))))))

end Good
end ZFF.Force.BV
