import Green53ProjectedFlatSizes
import Green53ExactFlatRanks

/-! # Both maximum dimensions increase by exactly the kernel dimension -/

open scoped Pointwise

namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  [Finite U] [Finite W]

theorem projection_ranks (L : W →ₗ[F] U) (onto : Function.Surjective L)
    {l a : ℕ} {A : Set U} (r : FlatRanks A l a) :
    FlatRanks (L ⁻¹' A) (l+Module.finrank F L.ker) (a+Module.finrank F L.ker) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro H inside
    let K := H.map L
    have hK : (K : Set U)⊆A := fun _ ⟨x,hx,e⟩ => e ▸ inside hx
    have le : H≤K.comap L := fun x hx => ⟨x,hx,rfl⟩
    exact (Submodule.finrank_mono le).trans ((linear_preimage_rank L onto K) ▸
      Nat.add_le_add_right (r.linear_bound K hK) _)
  · obtain ⟨H,inside,dim⟩ := r.linear_witness
    exact ⟨H.comap L,fun _ hx => inside hx,by rw [linear_preimage_rank L onto H,dim]⟩
  · intro S hit inside
    let T := S.map L.toAffineMap
    have hT : (T : Set U)⊆A := fun _ ⟨x,hx,e⟩ => e ▸ inside hx
    have nonempty : (T : Set U).Nonempty := hit.image _
    have le : S≤T.comap L.toAffineMap := fun x hx => ⟨x,hx,rfl⟩
    calc Module.finrank F S.direction ≤ Module.finrank F (T.comap L.toAffineMap).direction :=
            Submodule.finrank_mono (AffineSubspace.direction_le le)
         _ = Module.finrank F T.direction+Module.finrank F L.ker := affine_preimage_rank L onto T nonempty
         _ ≤ _ := Nat.add_le_add_right (r.affine_bound T nonempty hT) _
  · obtain ⟨T,⟨y,hy⟩,inside,dim⟩ := r.affine_witness
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨T.comap L.toAffineMap,⟨x,hy⟩,fun _ hx => inside hx,by
      rw [affine_preimage_rank L onto T ⟨L x,hy⟩,dim]⟩

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.projection_ranks
