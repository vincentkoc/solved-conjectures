import Green53HorizontalEqualValues

/-! # Freezing a surjective polar map on one coset -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V] [Fintype V]

def HasHorizontalFlat (f : U → V) (k : ℕ) : Prop :=
  ∃ (a : U) (H : Submodule F U), Module.finrank F U ≤ Module.finrank F H + k ∧
    ∀ h ∈ H, ∃ x, f x = f (x + (a+h))

theorem horizontal_of_surjective (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a))
    (a : U) (sur : Function.Surjective (B a)) :
    HasHorizontalFlat f ((Module.finrank F V)^2) := by
  classical
  obtain ⟨j,hj⟩ := (B a).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  let C := B.compl₂ j
  refine ⟨a,C.ker,?_,?_⟩
  · have rk := C.finrank_range_add_finrank_ker
    have le := Submodule.finrank_le C.range
    rw [Module.finrank_linearMap] at le
    simpa only [pow_two] using (show Module.finrank F U ≤
      Module.finrank F C.ker + Module.finrank F V * Module.finrank F V by omega)
  · intro h hh
    let b := f 0 + f (a+h)
    have eq' : B a (j b)=b := LinearMap.congr_fun hj b
    have hz : B h (j b)=0 := LinearMap.congr_fun (show C h=0 from hh) b
    have zero : f (j b) + f (j b + (a+h))=0 := by
      rw [quad,map_add,LinearMap.add_apply,eq',hz,add_zero]
      exact ZModModule.add_self b
    refine ⟨j b,?_⟩
    calc f (j b) = (f (j b) + f (j b + (a+h))) + f (j b + (a+h)) := by
           rw [add_assoc,ZModModule.add_self,add_zero]
         _ = _ := by rw [zero,zero_add]

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.HasHorizontalFlat
#print axioms Green53CommonShiftSpace.horizontal_of_surjective
