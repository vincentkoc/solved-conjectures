import Green53QuadraticPolarDegree
import Green53CommonCosetImages
import Green53HorizontalEqualValues

/-! # A common linear space of popular differences in all occupied quadratic fibres -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V]

theorem correcting_shift (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x,f x+f (x+a)=B a x+(f 0+f a)) (w x u : U)
    (same : f x=f (x+w)) (perp : B w u=0) : f (x+u)=f ((x+u)+w) := by
  have eq' : f (x+u)+f ((x+u)+w)=f x+f (x+w) := by
    rw [quad,quad,map_add,perp,add_zero]
  rw [same,ZModModule.add_self] at eq'
  calc f (x+u) = (f (x+u)+f ((x+u)+w))+f ((x+u)+w) := by rw [add_assoc,ZModModule.add_self,add_zero]
       _ = _ := by rw [eq',zero_add]

theorem common_quadratic_differences {d : ℕ} (f : U → Fin d → F)
    (B : U →ₗ[F] U →ₗ[F] (Fin d → F)) (quad : ∀ a x,f x+f (x+a)=B a x+(f 0+f a)) :
    ∃ W : Submodule F U,Module.finrank F U ≤ Module.finrank F W+(2^d-1)+3*d^2 ∧
      ∀ y∈Set.range f,∀ z∈W,Fintype.card U ≤
        (univ.filter (fun x => f x=y ∧ f (x+z)=y)).card * 2^(3*d) := by
  classical
  obtain ⟨T,dimT,all⟩ := common_coset_image f (quadratic_coordinates f B quad)
  obtain ⟨H,dimH,sol⟩ := horizontal_quadratic f B quad
  obtain ⟨W,inside,orth,dimW⟩ := restriction_kernel B H T
  refine ⟨W,?_,?_⟩
  · simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card] at dimH
    have dV : Module.finrank F (Fin d → F)=d := by simp
    rw [dV] at dimW
    have bd := Nat.mul_le_mul_right d dimT
    nlinarith
  · intro y hy z hz
    obtain ⟨x,same⟩ := sol z (inside hz)
    obtain ⟨u,hu,h⟩ := all x y hy
    exact quadratic_pair_count f B quad z y y ⟨x+u,h,(correcting_shift f B quad z x u same (orth z hz u hu)).symm.trans h⟩

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.correcting_shift
#print axioms Green53CommonShiftSpace.common_quadratic_differences
