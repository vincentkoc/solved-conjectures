import Green53CommonCosetImages
import Green53QuadraticPolarDegree
import Green53HorizontalEqualValues

/-! # Orthogonality to the correcting space and preservation of all derivative values -/

open scoped Pointwise

open Green53CommonShiftSpace
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup V] [Module F V]

structure RegularSpace (f : U → V) (B : U →ₗ[F] U →ₗ[F] V) where
  shifts : Submodule F U
  directions : Submodule F U
  realizes : ∀ x y, y ∈ Set.range f → ∃ u ∈ shifts, f (x+u)=y
  orthogonal : ∀ z ∈ directions, ∀ u ∈ shifts, B z u=0

theorem regular_directions {d : ℕ} (f : U → Fin d → F) (B : U →ₗ[F] U →ₗ[F] (Fin d → F))
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) :
    ∃ R : RegularSpace f B, Module.finrank F R.shifts ≤ 3*d ∧
      Module.finrank F U ≤ Module.finrank F R.directions + 3*d^2 := by
  obtain ⟨T,dim,hit⟩ := common_coset_image f (quadratic_coordinates f B quad)
  obtain ⟨H,_,perp,dimH⟩ := restriction_kernel B ⊤ T
  refine ⟨⟨T,H,hit,perp⟩,dim,?_⟩
  simp only [finrank_top] at dimH
  have dV : Module.finrank F (Fin d → F)=d := by simp
  rw [dV] at dimH
  have c := Nat.mul_le_mul_right d dim
  change Module.finrank F U ≤ Module.finrank F H + 3*d^2
  nlinarith

theorem translate_derivative (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a))
    (x u z : U) (perp : B z u=0) :
    f (x+u) + f ((x+u)+z) = f x + f (x+z) := by
  rw [quad,quad,map_add,perp,add_zero]

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.RegularSpace
#print axioms Green53QuadraticProfiles.regular_directions
#print axioms Green53QuadraticProfiles.translate_derivative
