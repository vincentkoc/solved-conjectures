import Erdos722ReciprocalSubfieldCentroid

/-! The sum of the rationally parametrized inverse circle measures
the defect of the quadratic equation at the image of a scalar basis. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset
open scoped Classical
variable {L : Type*} [Field L] (F : Subfield L) [Fintype F]

noncomputable def inverseParam (b t n : L) (u : F) : L :=
  ((u:L)^2-t*(u:L)+n)/((u:L)-b)

omit [Fintype F] in
theorem inverse_residual {b : L} (outside : b∉F) (t n : L) (u : F) :
    inverseParam F b t n u=(u:L)+(b-t)+(b^2-t*b+n)*((u:L)-b)⁻¹ := by
  have nz : (u:L)-b≠0 := sub_ne_zero.mpr fun h ↦ outside (h ▸ u.2)
  unfold inverseParam
  field_simp
  ring

theorem centroid_defect (large : 2<Fintype.card F) {b : L} (outside : b∉F) (t n : L) :
    (b^(Fintype.card F)-b)*(∑ u : F,inverseParam F b t n u)=b^2-t*b+n := by
  simp_rw [inverse_residual F outside]
  rw [sum_add_distrib,sum_add_distrib,scalar_sum F large,zero_add,sum_const,card_univ,nsmul_eq_mul,
    scalar_card_zero F,zero_mul,zero_add,←mul_sum]
  calc
    _ = (b^2-t*b+n)*((b^Fintype.card F-b)*∑ x : F,((x:L)-b)⁻¹) := by ring
    _ = _ := by rw [reciprocal_sum F outside,mul_one]

theorem affine_sum (large : 2<Fintype.card F) (c d : L) :
    (∑ u : F,(c+(u:L)*d))=0 := by
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,scalar_card_zero F,zero_mul,zero_add,←sum_mul,
    scalar_sum F large,zero_mul]

theorem root_of_line (large : 2<Fintype.card F) {b : L} (outside : b∉F) (t n : L) (c d : L)
    (param : F ≃ F) (line : ∀ u : F,inverseParam F b t n u=c+(param u:L)*d) : b^2-t*b+n=0 := by
  have sum : (∑ u : F,inverseParam F b t n u)=0 := by
    simp_rw [line]
    exact (Equiv.sum_comp param (fun u : F ↦ c+(u:L)*d)).trans (affine_sum F large c d)
  rw [←centroid_defect F large outside,sum,mul_zero]

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.inverseParam
#print axioms Erdos722.QuadraticCircleRigidity.inverse_residual
#print axioms Erdos722.QuadraticCircleRigidity.centroid_defect
#print axioms Erdos722.QuadraticCircleRigidity.affine_sum
#print axioms Erdos722.QuadraticCircleRigidity.root_of_line
