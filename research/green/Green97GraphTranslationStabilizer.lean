import Green97RowTranslationSubgroup

/-! The row group is the actual stabilizer of the graph under translations of the torus. -/

namespace Green97GraphTranslationStabilizer

open Green97RowTranslationSubgroup

variable {G : Type*} [AddCommGroup G]

def graphStabilizer (f : G → G) : AddSubgroup (G × G) where
  carrier := {p | Period f p.1 p.2}
  zero_mem' := by intro x; simp
  add_mem' := fun h j ↦ period_add h j
  neg_mem' := fun h ↦ period_neg h

theorem graph_membership (f : G → G) (a b : G) :
    (a,b) ∈ graphStabilizer f ↔ ∀ x y, f x = y ↔ f (x+a) = y+b := by
  constructor
  · intro h x y
    rw [show f (x+a) = f x+b from h x, add_left_inj]
  · intro h x
    exact (h x (f x)).mp rfl

noncomputable def rowProjection (f : G → G) : graphStabilizer f ≃+ rowGroup f :=
  AddEquiv.ofBijective
    (show graphStabilizer f →+ rowGroup f from
      { toFun := fun p ↦ ⟨p.val.1, p.val.2, p.property⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }) (by
      constructor
      · intro x y h
        have hf : x.val.1 = y.val.1 := congrArg Subtype.val h
        have hy : Period f x.val.1 y.val.2 := hf ▸ y.property
        exact Subtype.ext (Prod.ext hf (unique_column x.property hy))
      · rintro ⟨a, b, hab⟩
        exact ⟨⟨(a,b), hab⟩, rfl⟩)

theorem card_stabilizer (f : G → G) : Nat.card (graphStabilizer f) = Nat.card (rowGroup f) :=
  Nat.card_congr (rowProjection f).toEquiv

end Green97GraphTranslationStabilizer
