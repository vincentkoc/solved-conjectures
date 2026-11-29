import Green53HorizontalSquareBound
import Green53CommonQuadraticDifferences

/-! # Every occupied quadratic fibre has many representations on the same affine flat -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]

theorem common_affine_differences {d : ℕ} (f : U → Fin d → F)
    (B : U →ₗ[F] U →ₗ[F] (Fin d → F))
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) :
    ∃ (a : U) (W : Submodule F U), Module.finrank F U ≤ Module.finrank F W + 4*d^2 ∧
      ∀ y ∈ Set.range f, ∀ h ∈ W, Fintype.card U ≤
        (univ.filter (fun x => f x=y ∧ f (x+(a+h))=y)).card * 2^(3*d) := by
  classical
  obtain ⟨T,dimT,all⟩ := common_coset_image f (quadratic_coordinates f B quad)
  obtain ⟨H,_,orth,dimH⟩ := restriction_kernel B ⊤ T
  let g (x : H) := f x.val
  let C := B.compl₁₂ H.subtype H.subtype
  have dg : ∀ a x, g x + g (x+a) = C a x + (g 0 + g a) := fun a x => quad a.val x.val
  obtain ⟨a,K,dimK,sol⟩ := horizontal_square d g C (by simp) dg
  refine ⟨a.val,K.map H.subtype,?_,?_⟩
  · have dim := Submodule.finrank_map_subtype_eq H K
    simp only [finrank_top] at dimH
    have dV : Module.finrank F (Fin d → F)=d := by simp
    rw [dV] at dimH
    have c := Nat.mul_le_mul_right d dimT
    nlinarith
  · rintro y hy _ ⟨h,hh,rfl⟩
    obtain ⟨x,hx⟩ := sol h hh
    obtain ⟨u,hu,e⟩ := all x.val y hy
    have hz := H.add_mem a.property h.property
    have same := correcting_shift f B quad (a.val+h.val) x.val u hx (orth _ hz u hu)
    exact quadratic_pair_count f B quad _ y y ⟨x.val+u,e,same.symm.trans e⟩

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.common_affine_differences
