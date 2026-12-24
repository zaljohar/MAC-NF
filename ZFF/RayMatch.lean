import ZFF.RayProbes
import ZFF.RayDiagrams
import ZFF.SupportedFrames

/-!
# One supported power of the concrete graph carrier

The upper injection uses a small alphabet of diagrams over shortest
supports. The reverse injection uses one-step edge tests and tagged points.
The comparison concerns one pair of untyped incidence structures.
-/

namespace ZFF.Ray
open Graph
private theorem changeDomain {W I S G : Type} {U V : W → Prop} (eq : U = V)
    (act : G → S → S) (vertex : G → W → W)
    (u : ∀ g w, U w → U (vertex g w)) (v : ∀ g w, V w → V (vertex g w))
    (h : ∃ f : S → {r : Record W I // ValidRecord U r}, Function.Injective f ∧
      Function.Surjective f ∧ ∀ g x, f (act g x) = actRecord (vertex g) U (u g) (f x)) :
    ∃ f : S → {r : Record W I // ValidRecord V r}, Function.Injective f ∧
      Function.Surjective f ∧ ∀ g x, f (act g x) = actRecord (vertex g) V (v g) (f x) := by
  cases eq
  exact h

/-- All supported subsets are matched. No restricted subfamily is used. -/
theorem powerBijection (a b : Nat) (h : Nat → Nat) (hab : a < b)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) :
    ∃ f : (action a h).Supported → X b (fun i => h i - 1),
      Function.Injective f ∧ Function.Surjective f ∧
      ∀ g x, f ((action a h).moveSubset g x) =
        (action b (fun i => h i - 1)).point g (f x) := by
  have m := (action a h).supported_power_match (alphabet a b h hab cut) (cover a h)
    (stable h) (probes a b h ((cut b).mpr (Nat.le_refl b)))
  exact changeDomain (I := I b) (region_expanded a h) (action a h).moveSubset
    (action a h).vertex ((action a h).expanded_stable (stable h))
    (stable (fun i => h i - 1)) m

/-- Transport of all supported symmetric graph relations in both directions. -/
theorem powerTransport (a b : Nat) (h : Nat → Nat) (hab : a < b)
    (cut : ∀ i, h i = 0 ↔ i ≤ b) :
    Nonempty (EF.Transport
      (Graph.supportedFrame (action a h).vertex (action a h).moveSubset)
      (Graph.supportedFrame (action b (fun i => h i - 1)).vertex
        (action b (fun i => h i - 1)).point)) := by
  obtain ⟨f, inj, onto, eq⟩ := powerBijection a b h hab cut
  exact ⟨Graph.supportTransport (action a h).vertex (action a h).moveSubset
    (action b (fun i => h i - 1)).point f inj onto eq⟩

end ZFF.Ray
