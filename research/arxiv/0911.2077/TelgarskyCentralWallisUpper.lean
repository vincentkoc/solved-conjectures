import TelgarskyUpperHalfWindow

/-! An upper Wallis bound controls the binomial density relative to the Gaussian slope. -/

set_option pp.fullNames true

namespace Arxiv.«0911.2077».UpperHalf

/-- The normalized central binomial coefficient lies strictly below the Gaussian density factor. -/
theorem central_wallis_strict_upper (k : ℕ) :
    Real.pi * (k : ℝ) * ((2 * k).choose k : ℝ) ^ 2 < (4 ^ k : ℝ) ^ 2 := by
  have hw := Real.Wallis.le_W k
  rw [Real.Wallis.W_eq_factorial_ratio] at hw
  have hc := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at hc
  have hf : ((2 * k).factorial : ℝ) = ((2 * k).choose k : ℝ) * (k.factorial : ℝ) ^ 2 := by
    exact_mod_cast (show (2 * k).factorial = (2 * k).choose k * k.factorial ^ 2 by
      rw [← hc]; ring)
  have hC : 0 < ((2 * k).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (show k ≤ 2 * k by omega)
  have hF : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [hf] at hw
  have hd := (le_div_iff₀ (by positivity)).mp hw
  have hmul := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * (2 * (k : ℝ) + 2) by positivity)
  have htwo : (2 : ℝ) ^ (4 * k) = (4 ^ k : ℝ) ^ 2 := by
    rw [show 4 * k = 2 * k * 2 by omega, pow_mul, pow_mul]; norm_num
  rw [htwo] at hmul
  field_simp at hmul
  by_contra! h
  have hs := mul_le_mul_of_nonneg_right h
    (show 0 ≤ 4 * ((k : ℝ) + 1) by positivity)
  nlinarith only [hmul, hs, mul_pos Real.pi_pos (sq_pos_of_pos hC)]

#print axioms Arxiv.«0911.2077».UpperHalf.central_wallis_strict_upper

end Arxiv.«0911.2077».UpperHalf
