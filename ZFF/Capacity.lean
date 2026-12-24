import ZFF.BitSystem

namespace ZFF.Force

/-- A small supply large enough for all the seed indices, naturals, and
pairs of indices. The separate label type K adds one power set. -/
inductive Supply (I : Type) where
  | item : I → Supply I
  | number : Nat → Supply I
  | pair : Supply I → Supply I → Supply I

namespace Supply
variable {I : Type}

def join (s : Supply I × Supply I) : Supply I := pair s.1 s.2

theorem join_inj : Function.Injective (join (I := I)) := by
  intro x y h
  exact Prod.ext (Supply.pair.inj h).1 (Supply.pair.inj h).2

theorem number_inj : Function.Injective (number (I := I)) :=
  fun _ _ h => Supply.number.inj h

theorem item_inj : Function.Injective (item (I := I)) :=
  fun _ _ h => Supply.item.inj h

end Supply
end ZFF.Force
