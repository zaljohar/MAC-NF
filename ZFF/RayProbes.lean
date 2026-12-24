import ZFF.Concrete
import ZFF.Lower

/-!
Probe points for the ray graph.  Choose a vertex one level above the
target and ask for a single positive incidence among finitely many tests.
A second tag marks singletons in the tip colours of ray b.
-/
namespace ZFF.Ray

private def someIndex : (a : Nat) → I a
  | 0 => (0 : Nat)
  | _+1 => fun _ => False

private theorem tipInjective (b : Nat) : Function.Injective (Color.tip b) := by
  intro i j h
  cases h
  rfl

theorem isolateVertex (a : Nat) (h : Nat → Nat) (w : Vtx)
    (hw : (action a h).expanded (region h) w) (L : List Vtx) :
    ∃ z, region h z ∧ ∀ v ∈ L, ((action a h).edge z v ↔ w = v) := by
  let t := Universal.color w
  let c := Color.high (ray t) (level t)
  have bound : h (ray t) ≤ level t + 1 := by
    rw [region_expanded] at hw
    change h (ray t) - 1 ≤ level t at hw
    omega
  obtain ⟨z, hz, _, test⟩ := Universal.fresh allow allow_symm c L (fun v => w = v)
  refine ⟨z, ?_, ?_⟩
  · unfold region
    rw [hz]
    exact bound
  · intro v hv
    apply (test v hv).trans
    exact ⟨fun hh => hh.2, fun he => by subst v; exact ⟨⟨rfl,.inl rfl⟩,rfl⟩⟩

noncomputable def probes (a b : Nat) (h : Nat → Nat) (hb : h b = 0) :
    (action a h).ProbeData ((action a h).expanded (region h)) (I b) := by
  refine (action a h).recordProbes _ (I b) (someIndex a) (fun _ _ => rfl)
    (isolateVertex a h) (Color.tip b) (tipInjective b) ?_
  intro i
  obtain ⟨w,hw,_,_⟩ :=
    Universal.fresh allow allow_symm (.tip b i) [] (fun _ => False)
  refine ⟨w,?_,hw⟩
  unfold region
  rw [hw]
  exact Nat.le_of_eq hb

end ZFF.Ray
