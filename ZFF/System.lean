import ZFF.Site
namespace ZFF.Force
structure System (P : Type) [Site P] where
  build ::
  G : Type
  shift : G → Iso P
  unit : G
  mul : G → G → G
  inv : G → G
  shift_unit : ∀ p, (shift unit).f p = p
  shift_mul : ∀ g h p, (shift (mul g h)).f p = (shift g).f ((shift h).f p)
  shift_inv : ∀ g p, (shift (inv g)).f p = (shift g).g p
  often : (G → Prop) → Prop
  full : often (fun _ => True)
  upward : ∀ {A B}, often A → (∀ i, A i → B i) → often B
  both : ∀ {A B}, often A → often B → often (fun i => A i ∧ B i)
  conj : ∀ g {A}, often A → often (fun h => A (mul (inv g) (mul h g)))
end ZFF.Force
