import ZFF.Game
import ZFF.Ultraproduct

/-!
An ultraproduct of depth-i games permits any further finite play.
At stage k, coordinate i retains i-k rounds. Expired coordinates are
ignored only on the complement of a certified filter-large tail.
-/
namespace ZFF
universe u
namespace Limit
open UProd Board

variable (D : FreeFilter) {M : Nat → Type u}

def liftRel (R : ∀ i, M i → M i → Prop) : UProd D M → UProd D M → Prop :=
  Quotient.lift₂ (fun x y => D.big (fun i => R i (x i) (y i))) (by
    intro x y a b hx hy
    change D.big (fun i => x i = a i) at hx
    change D.big (fun i => y i = b i) at hy
    apply propext
    exact ⟨fun h => D.mono (D.inter h (D.inter hx hy))
      (fun _ z => z.2.1 ▸ z.2.2 ▸ z.1), fun h => D.mono (D.inter h (D.inter hx hy))
      (fun _ z => z.2.1.symm ▸ z.2.2.symm ▸ z.1)⟩)

def liftBoard (b : ∀ i, Board (M i)) : Board (UProd D M) where
  pt := liftRel D (fun i => (b i).pt)
  rel := liftRel D (fun i => (b i).rel)

theorem pt_mk (b : ∀ i, Board (M i)) (x y : ∀ i, M i) :
    (liftBoard D b).pt (mk D x) (mk D y) ↔ D.big (fun i => (b i).pt (x i) (y i)) :=
  Iff.rfl

theorem rel_mk (b : ∀ i, Board (M i)) (x y : ∀ i, M i) :
    (liftBoard D b).rel (mk D x) (mk D y) ↔ D.big (fun i => (b i).rel (x i) (y i)) :=
  Iff.rfl

variable (B : ∀ i, Base (M i)) (S P : ∀ i, M i)

theorem valid_lift (b : ∀ i, Board (M i)) (h : ∀ i, Valid (B i) (S i) (P i) (b i)) :
    Valid (base D B) (mk D S) (mk D P) (liftBoard D b) := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := surj D x
    obtain ⟨y,rfl⟩ := surj D y
    rw [pt_mk,mem_mk,mem_mk,← D.and,← D.imp]
    exact D.mono D.top fun i _ => (h i).points _ _
  · intro x y z w
    obtain ⟨x,rfl⟩ := surj D x
    obtain ⟨y,rfl⟩ := surj D y
    obtain ⟨z,rfl⟩ := surj D z
    obtain ⟨w,rfl⟩ := surj D w
    rw [pt_mk,pt_mk,mk_eq,mk_eq,← D.iff,← D.imp,← D.imp]
    exact D.mono D.top fun i _ => (h i).equal _ _ _ _
  · intro R Q x y z w
    obtain ⟨R,rfl⟩ := surj D R
    obtain ⟨Q,rfl⟩ := surj D Q
    obtain ⟨x,rfl⟩ := surj D x
    obtain ⟨y,rfl⟩ := surj D y
    obtain ⟨z,rfl⟩ := surj D z
    obtain ⟨w,rfl⟩ := surj D w
    rw [rel_mk,pt_mk,pt_mk,edge_mk,edge_mk,← D.iff,← D.imp,← D.imp,← D.imp]
    exact D.mono D.top fun i _ => (h i).test _ _ _ _ _ _

theorem extends_lift (b c : ∀ i, Board (M i)) (h : ∀ i, Extends (b i) (c i)) :
    Extends (liftBoard D b) (liftBoard D c) := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := surj D x
    obtain ⟨y,rfl⟩ := surj D y
    rw [pt_mk,pt_mk]
    exact fun hxy => D.mono hxy (fun i => (h i).pt _ _)
  · intro x y
    obtain ⟨x,rfl⟩ := surj D x
    obtain ⟨y,rfl⟩ := surj D y
    rw [rel_mk,rel_mk]
    exact fun hxy => D.mono hxy (fun i => (h i).rel _ _)

theorem answers_lift (b : ∀ i, Board (M i)) (x a d r q : ∀ i, M i)
    (h : D.big (fun i => Answers (B i) (S i) (P i) (b i) (x i) (a i) (d i) (r i) (q i))) :
    Answers (base D B) (mk D S) (mk D P) (liftBoard D b)
      (mk D x) (mk D a) (mk D d) (mk D r) (mk D q) := by
  unfold Answers
  rw [mem_mk,mem_mk,pt_mk,pt_mk,rel_mk,rel_mk,← D.imp,← D.imp,
    ← D.and,← D.and,← D.and]
  exact h

structure State where
  spent : Nat
  boards : ∀ i, Board (M i)
  won : ∀ i, Wins (B i) (S i) (P i) (i - spent) (boards i)

theorem local_step (s : State B S P) (x : ∀ i, M i) (i : Nat) :
    ∃ (c : Board (M i)) (a d r q : M i), Extends (s.boards i) c ∧
      (s.spent + 1 ≤ i → Answers (B i) (S i) (P i) c (x i) a d r q) ∧
      Wins (B i) (S i) (P i) (i - (s.spent+1)) c := by
  by_cases ht : s.spent + 1 ≤ i
  · have h := s.won i
    rw [show i - s.spent = i - (s.spent+1) + 1 by omega, Wins] at h
    obtain ⟨c,a,d,r,q,e,w,v⟩ := h.2 (x i)
    exact ⟨c,a,d,r,q,e,fun _ => w,v⟩
  · refine ⟨s.boards i,x i,x i,x i,x i,.refl _,fun h => (ht h).elim,?_⟩
    rw [show i - (s.spent+1) = 0 by omega]
    exact (s.won i).valid

theorem advance (s : State B S P) (x : UProd D M) :
    ∃ (t : State B S P) (a d r q : UProd D M),
      Extends (liftBoard D s.boards) (liftBoard D t.boards) ∧
      Answers (base D B) (mk D S) (mk D P) (liftBoard D t.boards) x a d r q := by
  obtain ⟨x,rfl⟩ := surj D x
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice (local_step B S P s x)
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice hc
  obtain ⟨d,hd⟩ := Classical.axiomOfChoice ha
  obtain ⟨r,hr⟩ := Classical.axiomOfChoice hd
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice hr
  let t : State B S P := ⟨s.spent+1,c,fun i => (hq i).2.2⟩
  exact ⟨t,mk D a,mk D d,mk D r,mk D q,
    extends_lift D _ c (fun i => (hq i).1),
    answers_lift D B S P c x a d r q (D.mono (D.tail (s.spent+1))
      fun i h => (hq i).2.1 h)⟩

def strategy (h : ∀ i, Wins (B i) (S i) (P i) i (Board.nil (M i))) :
    Strategy (base D B) (mk D S) (mk D P) (State B S P) where
  atIndex s := liftBoard D s.boards
  start := ⟨0,fun i => Board.nil (M i),fun i => h i⟩
  valid s := valid_lift D B S P s.boards (fun i => (s.won i).valid)
  step := advance D B S P

theorem power (h : ∀ i x, (B i).mem x (P i) ↔ Sub (B i) x (S i)) :
    ∀ x, (base D B).mem x (mk D P) ↔ Sub (base D B) x (mk D S) := by
  intro x
  obtain ⟨x,rfl⟩ := surj D x
  rw [mem_mk,sub_mk,← D.iff]
  exact D.mono D.top fun i _ => h i (x i)

end Limit
end ZFF
