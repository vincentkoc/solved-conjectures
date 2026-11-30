import CunninghamJonesDyadicIntegralCoordinates

/-! Clearing a common denominator gives a coefficient test for arbitrary dyadic polynomials. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial nonZeroDivisors Classical
noncomputable section

def fieldEval (z : Dyadic) : LocalPolynomial →+* Dyadic :=
  eval₂RingHom (algebraMap ℚ_[2] Dyadic) z

theorem fieldEval_map (z : Dyadic) (A : DyadicPolynomial) :
    fieldEval z (A.map embedTwo)=dyadicEval z A := by
  change eval₂ _ _ (A.map _)=_
  rw [eval₂_map]
  rfl

theorem field_coefficients_integral {a j : ℕ} (jp : 0<j) {W : LocalPolynomial}
    (deg : W.degree<(jonesSumPolynomial (4*a+2) j).degree)
    (bound : ∀ z∈((jonesSumPolynomial (4*a+2) j).map (Int.castRingHom Dyadic)).roots, ‖fieldEval z W‖≤1) :
    ∀ i,‖W.coeff i‖≤1 := by
  let M := nonZeroDivisors ℤ_[2]
  let A := IsLocalization.integerNormalization M W
  obtain ⟨b,hb,prod⟩ := IsLocalization.integerNormalization_spec M W
  have bn : b≠0 := nonZeroDivisors.ne_zero hb
  have ad : A.degree<(jonesSumPolynomial (4*a+2) j).degree :=
    (degree_mono (IsLocalization.integerNormalization_support M W)).trans_lt deg
  have scaled : A.map embedTwo=C (embedTwo b)*W := by
    change A.map (algebraMap ℤ_[2] ℚ_[2])=C (algebraMap ℤ_[2] ℚ_[2] b)*W
    rw [←smul_eq_C_mul,algebraMap_smul]
    exact prod
  have nb : ‖b‖=radius b.valuation := by
    simpa [radius,zpow_neg,one_div] using PadicInt.norm_eq_zpow_neg_valuation bn
  have div := dyadic_content_of_values jp b.valuation ad (by
    intro z hz
    have val := congrArg (fieldEval z) scaled
    rw [fieldEval_map,map_mul] at val
    have sc : fieldEval z (C (embedTwo b))=closureMap b := eval₂_C ..
    rw [val,sc,norm_mul,norm_closureMap,←nb]
    exact mul_le_of_le_one_right (norm_nonneg _) (bound z hz))
  intro i
  have ci := (integer_norm_threshold _ _).mpr ((C_dvd_iff_dvd_coeff ..).mp div i)
  rw [←nb] at ci
  have cf := congrArg (fun P : LocalPolynomial => P.coeff i) scaled
  simp only [coeff_map,coeff_C_mul] at cf
  have n := congrArg norm cf
  rw [norm_mul] at n
  change ‖A.coeff i‖ = ‖b‖ * ‖W.coeff i‖ at n
  have ne : 0<‖b‖ := norm_pos_iff.mpr bn
  exact (le_of_mul_le_mul_left (show ‖b‖ * ‖W.coeff i‖ ≤ ‖b‖ * 1 by simpa [←n] using ci) ne)

theorem integral_coordinates_of_values {a j : ℕ} (jp : 0<j) {W : LocalPolynomial}
    (deg : W.degree<(jonesSumPolynomial (4*a+2) j).degree)
    (bound : ∀ z∈((jonesSumPolynomial (4*a+2) j).map (Int.castRingHom Dyadic)).roots, ‖fieldEval z W‖≤1) :
    ∃ A : DyadicPolynomial,A.map embedTwo=W := by
  apply (mem_lifts W).mp
  apply (lifts_iff_coeff_lifts W).mpr
  intro i
  exact ⟨⟨W.coeff i,field_coefficients_integral jp deg bound i⟩,rfl⟩

#print axioms field_coefficients_integral
#print axioms integral_coordinates_of_values
end
end CunninghamChain.JonesFactorCounting
