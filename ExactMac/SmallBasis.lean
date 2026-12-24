import BoffaF.Definitions
import Mathlib.Data.Quot

/-!
# A small model of the five axioms

The given carrier may lie in an arbitrary Lean universe. We close one
constant under the five operations, unordered pairing, a distinguishing
member, and the witnesses in the three existential membership rules.
The quotient of finite expressions lives in Type 0.

In particular the universal test for an unordered pair is reflected.
For this we first establish extensionality by distinguishing members
and then compare with the actual pair in the small carrier.
-/

namespace ExactMac.WitnessHull

open FiveAxiomBasis

universe u

inductive Op where
  | stroke
  | singleton
  | pair
  | unionOp
  | composition
  | distinguish
  | unionWitness
  | compWitness (i : Fin 5)
  | interWitness (i : Fin 3)

inductive Expr where
  | seed
  | app (o : Op) (a b c : Expr)

noncomputable def pick {T : Type u} (d : T) (P : T → Prop) : T := by
  classical
  exact if h : ∃ t, P t then h.choose else d

theorem pick_spec {T : Type u} (d : T) (P : T → Prop) (h : ∃ t, P t) :
    P (pick d P) := by
  classical
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec

variable {X : Type u} (N : Basis X)

def CW (a b y : X) (w : Fin 5 → X) : Prop :=
  Pair N y (w 0) (w 2) ∧ N.mem (w 3) a ∧ N.mem (w 4) b ∧
  Pair N (w 3) (w 0) (w 1) ∧ Pair N (w 4) (w 1) (w 2)

def IW (y : X) (w : Fin 3 → X) : Prop :=
  Pair N y (w 0) (w 1) ∧ N.mem (w 2) (w 0) ∧ N.mem (w 2) (w 1)

noncomputable def operation (o : Op) (a b c : X) : X :=
  match o with
  | .stroke => N.stroke a b
  | .singleton => N.singleton a
  | .pair => UPair N a b
  | .unionOp => N.sUnion a
  | .composition => N.ucomp a b
  | .distinguish => pick a (fun z => ¬ (N.mem z a ↔ N.mem z b))
  | .unionWitness => pick a (fun k => N.mem k a ∧ N.mem b k)
  | .compWitness i => pick (fun _ : Fin 5 => a) (CW N a b c) i
  | .interWitness i => pick (fun _ : Fin 3 => a) (IW N a) i

noncomputable def eval : Expr → X
  | .seed => N.interRel
  | .app o a b c => operation N o (eval a) (eval b) (eval c)

def kernel : Setoid Expr where
  r a b := eval N a = eval N b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

abbrev Carrier := Quotient (kernel N)

noncomputable def emb (x : Carrier N) : X :=
  eval N (Quotient.out x)

theorem emb_mk (t : Expr) : emb N (Quotient.mk (kernel N) t) = eval N t := by
  change (kernel N).r (Quotient.out (Quotient.mk (kernel N) t)) t
  exact Quotient.exact (Quotient.out_eq (Quotient.mk (kernel N) t))

theorem emb_eq (a b : Carrier N) : emb N a = emb N b ↔ a = b := by
  constructor
  · intro h
    have same : Quotient.mk (kernel N) (Quotient.out a) =
        Quotient.mk (kernel N) (Quotient.out b) := Quotient.sound h
    exact (Quotient.out_eq a).symm.trans (same.trans (Quotient.out_eq b))
  · exact congrArg (emb N)

def seed : Carrier N := Quotient.mk (kernel N) .seed

noncomputable def act (o : Op) (a b c : Carrier N) : Carrier N :=
  Quotient.mk (kernel N) (.app o (Quotient.out a) (Quotient.out b) (Quotient.out c))

theorem emb_act (o : Op) (a b c : Carrier N) :
    emb N (act N o a b c) = operation N o (emb N a) (emb N b) (emb N c) :=
  emb_mk N (.app o (Quotient.out a) (Quotient.out b) (Quotient.out c))

theorem emb_seed : emb N (seed N) = N.interRel :=
  emb_mk N .seed

def R (a b : Carrier N) : Prop := N.mem (emb N a) (emb N b)

variable (he : ∀ a b, (∀ z, N.mem z a ↔ N.mem z b) → a = b)

include he in
theorem extensional (a b : Carrier N) (h : ∀ z, R N z a ↔ R N z b) : a = b := by
  classical
  apply (emb_eq N a b).mp
  apply he
  intro z
  by_contra bad
  let P := fun t => ¬ (N.mem t (emb N a) ↔ N.mem t (emb N b))
  have hp := pick_spec (emb N a) P ⟨z,bad⟩
  apply hp
  have f := h (act N .distinguish a b a)
  unfold R at f
  rw [emb_act] at f
  exact f

include he in
theorem pair_iff (p a b : Carrier N) :
    Pair N (emb N p) (emb N a) (emb N b) ↔
    ∀ z, R N z p ↔ z = a ∨ z = b := by
  constructor
  · intro h z
    exact (h (emb N z)).trans (or_congr (emb_eq N z a) (emb_eq N z b))
  · intro h
    have e : p = act N .pair a b a := by
      apply extensional N he
      intro z
      rw [h z]
      unfold R
      rw [emb_act]
      change _ ↔ N.mem (emb N z) (UPair N (emb N a) (emb N b))
      rw [mem_upair,emb_eq,emb_eq]
    rw [e,emb_act]
    exact pair_upair N (emb N a) (emb N b)

theorem union_rule (a y : Carrier N) :
    R N y (act N .unionOp a a a) ↔ ∃ k, R N k a ∧ R N y k := by
  change N.mem (emb N y) (emb N (act N .unionOp a a a)) ↔ _
  rw [emb_act]
  change N.mem (emb N y) (N.sUnion (emb N a)) ↔ _
  rw [N.mem_sUnion]
  constructor
  · intro h
    refine ⟨act N .unionWitness a y a, ?_⟩
    unfold R
    rw [emb_act]
    exact pick_spec (emb N a) (fun k => N.mem k (emb N a) ∧ N.mem (emb N y) k) h
  · rintro ⟨k,hk,hy⟩
    exact ⟨emb N k,hk,hy⟩

include he in
theorem composition_rule (a b y : Carrier N) :
    R N y (act N .composition a b a) ↔
    ∃ x t z r s : Carrier N,
      (∀ u, R N u y ↔ u = x ∨ u = z) ∧ R N r a ∧ R N s b ∧
      (∀ u, R N u r ↔ u = x ∨ u = t) ∧
      (∀ u, R N u s ↔ u = t ∨ u = z) := by
  change N.mem (emb N y) (emb N (act N .composition a b a)) ↔ _
  rw [emb_act]
  change N.mem (emb N y) (N.ucomp (emb N a) (emb N b)) ↔ _
  rw [N.mem_ucomp]
  constructor
  · rintro ⟨x,t,z,r,s,hy,hr,hs,hpr,hps⟩
    let P := CW N (emb N a) (emb N b) (emb N y)
    have existsW : ∃ f, P f :=
      ⟨![x,t,z,r,s],hy,hr,hs,hpr,hps⟩
    let d := fun _ : Fin 5 => emb N a
    let w := fun i => act N (.compWitness i) a b y
    have hw : P (emb N ∘ w) := by
      have hw' : emb N ∘ w = pick d P :=
        funext (fun i => emb_act N (.compWitness i) a b y)
      rw [hw']
      exact pick_spec d P existsW
    exact ⟨w 0,w 1,w 2,w 3,w 4,
      (pair_iff N he y (w 0) (w 2)).mp hw.1,
      hw.2.1,hw.2.2.1,
      (pair_iff N he (w 3) (w 0) (w 1)).mp hw.2.2.2.1,
      (pair_iff N he (w 4) (w 1) (w 2)).mp hw.2.2.2.2⟩
  · rintro ⟨x,t,z,r,s,hy,hr,hs,hpr,hps⟩
    exact ⟨emb N x,emb N t,emb N z,emb N r,emb N s,
      (pair_iff N he y x z).mpr hy,hr,hs,
      (pair_iff N he r x t).mpr hpr,(pair_iff N he s t z).mpr hps⟩

include he in
theorem intersection_rule (y : Carrier N) :
    R N y (seed N) ↔ ∃ a b c : Carrier N,
      (∀ u, R N u y ↔ u = a ∨ u = b) ∧ R N c a ∧ R N c b := by
  change N.mem (emb N y) (emb N (seed N)) ↔ _
  rw [emb_seed,N.mem_interRel]
  constructor
  · rintro ⟨a,b,c,hp,ha,hb⟩
    let P := IW N (emb N y)
    have existsW : ∃ f, P f := ⟨![a,b,c],hp,ha,hb⟩
    let d := fun _ : Fin 3 => emb N y
    let w := fun i => act N (.interWitness i) y y y
    have hw : P (emb N ∘ w) := by
      have hw' : emb N ∘ w = pick d P :=
        funext (fun i => emb_act N (.interWitness i) y y y)
      rw [hw']
      exact pick_spec d P existsW
    exact ⟨w 0,w 1,w 2,(pair_iff N he y (w 0) (w 1)).mp hw.1,hw.2.1,hw.2.2⟩
  · rintro ⟨a,b,c,hp,ha,hb⟩
    exact ⟨emb N a,emb N b,emb N c,(pair_iff N he y a b).mpr hp,ha,hb⟩

include N he in
theorem lower : BoffaF.HasNF := by
  let small : Basis (Carrier N) := {
    mem := R N
    stroke := fun a b => act N .stroke a b a
    mem_stroke := by
      intro a b y
      change N.mem (emb N y) (emb N (act N .stroke a b a)) ↔ _
      rw [emb_act]
      exact N.mem_stroke (emb N a) (emb N b) (emb N y)
    singleton := fun a => act N .singleton a a a
    mem_singleton := by
      intro a y
      change N.mem (emb N y) (emb N (act N .singleton a a a)) ↔ _
      rw [emb_act]
      exact (N.mem_singleton (emb N a) (emb N y)).trans (emb_eq N y a)
    sUnion := fun a => act N .unionOp a a a
    mem_sUnion := union_rule N
    ucomp := fun a b => act N .composition a b a
    mem_ucomp := composition_rule N he
    interRel := seed N
    mem_interRel := intersection_rule N he }
  exact ⟨Carrier N,small,extensional N he⟩

end ExactMac.WitnessHull
