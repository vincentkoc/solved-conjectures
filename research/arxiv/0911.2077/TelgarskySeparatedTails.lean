import TelgarskyUpperHalfWindow

/-! Elementary exponential bounds at two nearby but distinct central biases. -/

set_option pp.fullNames true

open Finset ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

theorem upper_bias_prefix_bound (k : ℕ) {p : ℝ} (hp : 1 / 2 ≤ p) (hq : p ≤ 1) :
    binomialPrefix (2 * k) k p ≤ (4 * (p * (1 - p))) ^ k := by
  have hp₀ : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ 1 - p := sub_nonneg.mpr hq
  have he (i : ℕ) (hi : i ∈ range k) :
      p ^ i * (1 - p) ^ (2 * k - i) ≤ (p * (1 - p)) ^ k := by
    have hi' := mem_range.mp hi
    rw [show 2 * k - i = k + (k - i) by omega, pow_add, mul_pow]
    calc
      _ = p ^ i * (1 - p) ^ (k - i) * (1 - p) ^ k := by ring
      _ ≤ p ^ i * p ^ (k - i) * (1 - p) ^ k := by gcongr; linarith
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hi'.le]
  unfold binomialPrefix
  calc
    _ ≤ ∑ i ∈ range k, ((2 * k).choose i : ℝ) * (p * (1 - p)) ^ k := by
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (he i hi) (Nat.cast_nonneg _)
    _ = (∑ i ∈ range k, ((2 * k).choose i : ℝ)) * (p * (1 - p)) ^ k := by rw [sum_mul]
    _ ≤ (∑ i ∈ range (2 * k + 1), ((2 * k).choose i : ℝ)) * (p * (1 - p)) ^ k := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (mul_nonneg hp₀ hq₀) _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (show k ≤ 2*k+1 by omega)) (by intros; positivity)
    _ = _ := by
      have hs : (∑ i ∈ range (2 * k + 1), ((2 * k).choose i : ℝ)) = (2 : ℝ) ^ (2 * k) := by
        exact_mod_cast Nat.sum_range_choose (2 * k)
      simp only [hs,pow_mul,mul_pow]
      norm_num

/-- A unit interval under the standard density provides an absolute lower bound for its CDF. -/
theorem gaussian_unit_lower {z : ℝ} (hz : z ≤ 0) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z - 1)^2 / 2) ≤ cdf (gaussianReal 0 1) z := by
  let F := fun x => cdf (gaussianReal 0 1) x
  obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope F (gaussianPDFReal 0 1)
    (show z - 1 < z by linarith)
    (fun u _ => (normal_cdf_derivative u).continuousAt.continuousWithinAt)
    (fun u _ => normal_cdf_derivative u)
  rw [show z - (z - 1) = 1 by ring, div_one] at hs
  have hsq : x ^ 2 ≤ (z - 1)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1.le) (show 0 ≤ -(x + (z - 1)) by linarith [hx.2])]
  have he : Real.exp (-(z - 1)^2 / 2) ≤ Real.exp (-x^2 / 2) := Real.exp_le_exp.mpr (by linarith)
  have h := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one,sub_zero] at hs
  exact h.trans (hs.trans_le (sub_le_self _ (cdf_nonneg (gaussianReal 0 1) _)))

#print axioms Arxiv.«0911.2077».UpperHalf.upper_bias_prefix_bound
#print axioms Arxiv.«0911.2077».UpperHalf.gaussian_unit_lower

end Arxiv.«0911.2077».UpperHalf
