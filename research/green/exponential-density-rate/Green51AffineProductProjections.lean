import Green51PolynomialDensityWitnesses

/-! # Affine dimensions of sections in product sets -/

open scoped Pointwise

open Module Green53BasisHoles
namespace Green51ExponentialDensityRate
open scoped Classical
local notation "F" => ZMod 2
variable {G H : Type*} [AddCommGroup G] [Module F G] [FiniteDimensional F G]
  [AddCommGroup H] [Module F H] [FiniteDimensional F H]

theorem rank_le_project (W : Submodule F (G×H)) :
    finrank F W≤finrank F (W.map (LinearMap.fst F G H))+finrank F (W.map (LinearMap.snd F G H)) := by
  let f := LinearMap.fst F G H
  let g := LinearMap.snd F G H
  let a := (f.comp W.subtype).codRestrict (W.map f) (fun x => ⟨x.val,x.property,rfl⟩)
  let b := (g.comp W.subtype).codRestrict (W.map g) (fun x => ⟨x.val,x.property,rfl⟩)
  have inj : Function.Injective (a.prod b) := by
    intro x y same
    apply Subtype.ext
    exact Prod.ext (congrArg (fun z => (z.1:G)) same) (congrArg (fun z => (z.2:H)) same)
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective inj

theorem product_dimension_le (A : Set G) (B : Set H) :
    maxCosetDim F (G×H) (A ×ˢ B)≤ maxCosetDim F G A+maxCosetDim F H B := by
  rw [maxCosetDim]
  refine csSup_le ?_ ?_
  · exact ⟨0,⊥,by simp,by simp⟩
  rintro _ ⟨S,inside,rfl⟩
  let f := LinearMap.fst F G H
  let g := LinearMap.snd F G H
  have left : ((S.map f.toAffineMap:Set G))⊆A := by
    rintro _ ⟨x,hx,rfl⟩; exact (inside hx).1
  have right : ((S.map g.toAffineMap:Set H))⊆B := by
    rintro _ ⟨x,hx,rfl⟩; exact (inside hx).2
  have l := maxCosetDim_mono F G left
  have r := maxCosetDim_mono F H right
  rw [maxCosetDim_affineSubspace,AffineSubspace.map_direction] at l r
  exact (rank_le_project S.direction).trans (Nat.add_le_add l r)

theorem image_dimension_le (e : G ≃ₗ[F] H) (B : Set H) :
    maxCosetDim F G (e ⁻¹' B)≤ maxCosetDim F H B := by
  rw [maxCosetDim]
  refine csSup_le ?_ ?_
  · exact ⟨0,⊥,by simp,by simp⟩
  rintro _ ⟨S,inside,rfl⟩
  have sub : ((S.map e.toLinearMap.toAffineMap:Set H))⊆B := by
    rintro _ ⟨x,hx,rfl⟩; exact inside hx
  have le := maxCosetDim_mono F H sub
  rw [maxCosetDim_affineSubspace,AffineSubspace.map_direction] at le
  exact (S.direction.equivMapOfInjective e.toLinearMap e.injective).finrank_eq.le.trans le

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.rank_le_project
#print axioms Green51ExponentialDensityRate.product_dimension_le
#print axioms Green51ExponentialDensityRate.image_dimension_le
