import ZFF.Enumerations

/-!
Combining the least-support record injection and a reverse coding with
the same equivariance gives a bijection with all supported subsets.
-/
namespace ZFF.Graph.FreshAction

universe u v w z t
variable {G : Type u} {W : Type v} {X : Type w} {C : Type z} {I : Type t}
variable (P : FreshAction G W X C)

theorem expanded_stable {V : W → Prop} (stable : ∀ g w, V w → V (P.vertex g w)) :
    ∀ g w, P.expanded V w → P.expanded V (P.vertex g w) := by
  intro g w h
  rcases h with hv | ⟨u, hu, hw⟩
  · exact .inl (stable g w hv)
  · exact .inr ⟨P.vertex g u, stable g u hu, (P.edge_map g w u).mpr hw⟩

theorem moveSubset_inverse (g : G) (Y : P.Supported) :
    P.moveSubset (P.inv g) (P.moveSubset g Y) = Y := by
  apply Subtype.ext
  funext x
  change Y.val (P.point (P.inv g) (P.point (P.inv (P.inv g)) x)) = Y.val x
  rw [P.point_right]

theorem match_records {V : W → Prop} (A : P.Alphabet I)
    (cover : P.coveredBy V) (stable : ∀ g w, V w → V (P.vertex g w))
    (lower : ∃ j : {r : Record W I // ValidRecord (P.expanded V) r} → P.Supported,
      Function.Injective j ∧ ∀ g r,
        j (actRecord (P.vertex g) (P.expanded V) (P.expanded_stable stable g) r) =
          P.moveSubset g (j r)) :
    ∃ f : P.Supported → {r : Record W I // ValidRecord (P.expanded V) r},
      Function.Injective f ∧ Function.Surjective f ∧ ∀ g Y,
        f (P.moveSubset g Y) =
          actRecord (P.vertex g) (P.expanded V) (P.expanded_stable stable g) (f Y) := by
  obtain ⟨i, hi, ei, localNames⟩ := P.local_upper_injection A cover stable
  obtain ⟨j, hj, ej⟩ := lower
  let u : P.Supported → {r : Record W I // ValidRecord (P.expanded V) r} :=
    fun Y => ⟨i Y, localNames Y⟩
  let act := fun g =>
    actRecord (I := I) (P.vertex g) (P.expanded V) (P.expanded_stable stable g)
  have hu : Function.Injective u := by
    intro Y Z heq
    exact hi (congrArg Subtype.val heq)
  have eu : ∀ g Y, u (P.moveSubset g Y) = act g (u Y) :=
    fun g Y => Subtype.ext (ei g Y)
  exact CantorBernstein.equivariant u j P.moveSubset act
    (fun g => ⟨P.inv g, P.moveSubset_inverse g⟩) eu ej hu hj

end ZFF.Graph.FreshAction
