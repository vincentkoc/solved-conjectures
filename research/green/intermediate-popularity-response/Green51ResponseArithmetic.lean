import Mathlib

/-! # Converting row bounds to a relative representation shortfall -/

open scoped Pointwise

open Real
namespace Green51DensityResponse

theorem shortfall_bracket {R u e x a b : ℝ} (pos : 0 ≤ R) (shift : 0 ≤ u) (small : u ≤ 1/2)
    (error : 0 ≤ e) (size : e ≤ 1/2) (xpos : 0 ≤ x) (lo : 0 ≤ a) (hi : 0 ≤ b)
    (upper : (1-u)*R ≤ 1-a*x+e) (lower : 1-b*x ≤ (1+e)*R) :
    a*x-(e+3*u) ≤ 1-R ∧ 1-R ≤ b*x+e := by
  have cap : R ≤ 3 := by nlinarith only [upper,mul_nonneg lo xpos,mul_le_mul_of_nonneg_right small pos,size]
  constructor
  · nlinarith only [upper,mul_le_mul_of_nonneg_left cap shift]
  · by_cases r : R ≤ 1
    · nlinarith only [lower,mul_le_mul_of_nonneg_left r error]
    · linarith only [not_le.mp r,mul_nonneg hi xpos,error]

end Green51DensityResponse

#print axioms Green51DensityResponse.shortfall_bracket
