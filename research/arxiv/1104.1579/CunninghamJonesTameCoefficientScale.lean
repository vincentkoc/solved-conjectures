import CunninghamJonesTameIntegralReduction
import Mathlib.Algebra.Polynomial.Lifts

/-! Normalize a nonzero dyadic polynomial by a largest coefficient.
The resulting integral polynomial has nonzero binary reduction. -/
namespace CunninghamChain.JonesFactorCounting.TameFields
open Polynomial Finset
open scoped Classical
noncomputable section

theorem scaled_coefficients {P : ℚ_[2][X]} (nz : P≠0) :
    ∃ c : ℚ_[2],c≠0 ∧ ∃ R : DyadicPolynomial,
      P=C c*R.map embedTwo ∧ R.map PadicInt.toZMod≠0 ∧ R.natDegree=P.natDegree := by
  obtain ⟨k,hk,maximal⟩ := P.support.exists_max_image (fun i => ‖P.coeff i‖) (support_nonempty.mpr nz)
  let c := P.coeff k
  have cn : c≠0 := mem_support_iff.mp hk
  let S := C c⁻¹*P
  have bound (i : ℕ) : ‖S.coeff i‖≤1 := by
    have h : ‖P.coeff i‖≤‖c‖ := by
      by_cases hi : i∈P.support
      · exact maximal i hi
      · rw [notMem_support_iff.mp hi,norm_zero];exact norm_nonneg _
    change ‖(C c⁻¹*P).coeff i‖≤1
    rw [coeff_C_mul,norm_mul,norm_inv,mul_comm,←div_eq_mul_inv]
    exact (div_le_one (norm_pos_iff.mpr cn)).mpr h
  obtain ⟨R,eq⟩ : S∈lifts embedTwo := (lifts_iff_coeff_lifts _).mpr fun i => ⟨⟨_,bound i⟩,rfl⟩
  change R.map embedTwo=S at eq
  have pk : R.coeff k=1 := by
    apply Subtype.val_injective
    change embedTwo (R.coeff k)=1
    rw [←coeff_map,eq,coeff_C_mul]
    exact inv_mul_cancel₀ cn
  have rn : R.map PadicInt.toZMod≠0 := by
    intro zero
    have h := congrArg (fun T : Binary => T.coeff k) zero
    simp only [coeff_map,pk,map_one,coeff_zero] at h
    exact one_ne_zero h
  have orig : P=C c*R.map embedTwo := by
    rw [eq,show S=C c⁻¹*P from rfl,←mul_assoc,←C_mul,mul_inv_cancel₀ cn,C_1,one_mul]
  refine ⟨c,cn,R,orig,rn,?_⟩
  rw [orig,natDegree_C_mul cn,natDegree_map_eq_of_injective (show Function.Injective embedTwo from Subtype.val_injective)]

#print axioms scaled_coefficients
end
end CunninghamChain.JonesFactorCounting.TameFields
