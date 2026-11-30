import CunninghamJonesMonogenicDyadicOrder

/-! A quartic shows that testing every integral threshold allows fractional root valuations. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

def quarticTest : ℤ[X] := X*(X-1)

theorem quartic_test_strict (a : ℕ) {z : Dyadic}
    (hz : z∈((jonesSumPolynomial (4*a+2) 4).map (Int.castRingHom Dyadic)).roots) :
    ‖atRoot z quarticTest‖<1 := by
  let P := jonesSumPolynomial (4*a+2) 4
  have zp : ‖z‖≤1 := finite_root_norm_le (by decide : 0<4) (m:=4*a+2) (isRoot_of_mem_roots (by
    rwa [finite_map_int]))
  have even : (reduction 1) ((4*a+2:ℕ):ℤ)=0 := by
    change ((4*a+2:ℕ):ZMod 2)=0
    exact (ZMod.natCast_eq_zero_iff ..).mpr (by omega)
  have same : (quarticTest^3).map (reduction 1)=(P*X^2).map (reduction 1) := by
    have val : P=C ((4*a+2:ℕ):ℤ)+X+X^2+X^3+X^4 := by
      simp [P,jonesSumPolynomial,Finset.sum_range_succ];ring
    rw [val]
    simp only [quarticTest,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_one,
      Polynomial.map_X,Polynomial.map_add,Polynomial.map_C,even,Polynomial.C_0,zero_add]
    change ((X:Binary)*(X-1))^3=(X+X^2+X^3+X^4)*X^2
    have two : (2:Binary)=0 := CharP.cast_eq_zero Binary 2
    linear_combination (-2*X^5+X^4-X^3)*two
  have delta := congruent_eval same zp
  have van : atRoot z P=0 := by
    change eval₂ _ z P=0
    rw [←eval_map]
    exact isRoot_of_mem_roots hz
  rw [map_sub,map_pow,map_mul,van,zero_mul,sub_zero,norm_pow] at delta
  by_contra! hi
  have lo := one_le_pow₀ (n:=3) hi
  norm_num [radius] at delta
  linarith

theorem quartic_test_fractional (a : ℕ) :
    ∃ z∈((jonesSumPolynomial (4*a+2) 4).map (Int.castRingHom Dyadic)).roots,
       (2:ℝ)⁻¹<‖atRoot z quarticTest‖ ∧ ‖atRoot z quarticTest‖<1 := by
  by_contra! all
  have b : rootBound (jonesSumPolynomial (4*a+2) 4) quarticTest 1 := by
    intro z hz
    have high := quartic_test_strict a hz
    by_contra! lt
    exact high.not_ge (all z hz (by simpa [radius] using lt))
  have degree : quarticTest.degree<(jonesSumPolynomial (4*a+2) 4).degree := by
    rw [degree_eq_natDegree ((jonesSumPolynomial_shape _ _).2 (by decide)).ne_zero,
      (jonesSumPolynomial_shape _ _).1]
    have lin : (X-1:ℤ[X]).degree=1 := by simpa using degree_X_sub_C (1:ℤ)
    norm_num [quarticTest,degree_mul,degree_X,lin]
  have div := (C_dvd_iff_dvd_coeff ..).mp (even_coefficients_of_root_bound (by decide) degree b) 2
  have c : quarticTest.coeff 2=1 := by
    rw [quarticTest,mul_sub,mul_one,←pow_two]
    norm_num [coeff_X]
  norm_num [c] at div

#print axioms quartic_test_fractional
end
end CunninghamChain.JonesFactorCounting
