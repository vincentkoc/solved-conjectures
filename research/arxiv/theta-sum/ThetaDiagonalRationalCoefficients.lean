import ThetaDiagonalBernoulliValues

/-! Rational coefficients in the finite evaluation polynomial. -/
namespace Arxiv.«2501.03234».ThetaDiagonalRationalCoefficients
open Real Finset ThetaDiagonalBernoulliValues
noncomputable section

def ratio (r : ℕ) : ℚ := (-1:ℚ)^(r+2)*2^(2*r+1)*bernoulli (2*r+2)/(2*r+2).factorial
def outer (r : ℕ) : ℚ := 2*ratio r/(2:ℚ)^(2*r+1)
def odd (r : ℕ) : ℚ := (1-((2:ℚ)^(2*r+2))⁻¹)*ratio r
def main (r : ℕ) : ℚ := outer r*odd r*2/(2*(r:ℚ)+1)
def cross (r s : ℕ) : ℚ := outer r*odd r*outer s/(2*(r:ℚ)+2*(s:ℚ)+3)

theorem ratio_eq (r : ℕ) : evenValue r=(ratio r:ℝ)*π^(2*r+2) := by
  dsimp [evenValue,ratio];push_cast;ring

theorem ratio_nonneg (r : ℕ) : 0≤(ratio r:ℝ) := by
  have h : 0≤ThetaCotangentDefectPolynomial.coefficient r := tsum_nonneg (fun j => by
    unfold ThetaCotangentDefectSeries.base;positivity)
  rw [coefficient_eq,ratio_eq] at h
  exact (mul_nonneg_iff_of_pos_right (pow_pos pi_pos _)).mp h

theorem outer_nonneg (r : ℕ) : 0≤(outer r:ℝ) := by
  dsimp [outer];push_cast;positivity [ratio_nonneg r]

theorem odd_nonneg (r : ℕ) : 0≤(odd r:ℝ) := by
  dsimp [odd];push_cast
  apply mul_nonneg _ (ratio_nonneg r)
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1:ℝ)≤2)))

theorem main_nonneg (r : ℕ) : 0≤(main r:ℝ) := by
  dsimp [main];push_cast;positivity [odd_nonneg r,outer_nonneg r]

theorem cross_nonneg (r s : ℕ) : 0≤(cross r s:ℝ) := by
  dsimp [cross];push_cast;positivity [odd_nonneg r,outer_nonneg r,outer_nonneg s]

#print axioms ratio_eq
#print axioms main_nonneg
#print axioms cross_nonneg
end
end Arxiv.«2501.03234».ThetaDiagonalRationalCoefficients
