import TelgarskyCentralWallisUpper

/-! Convert the upper Wallis bound to a strict comparison of the two probability slopes. -/

set_option pp.fullNames true

namespace Arxiv.«0911.2077».UpperHalf

theorem squared_slope_upper (k : ℕ) (hk : 0 < k) {p v b g E L : ℝ}
    (hp : 0 < p) (hv : 0 < v) (hg₀ : 0 ≤ g) (hE : 0 < E) (hL : 0 < L)
    (hb : p * b = (k : ℝ) * ((2 * k).choose k : ℝ) * v ^ k)
    (hg : g ^ 2 * (16 * Real.pi * v ^ 3) = (k : ℝ) * E)
    (he : (4 * v) ^ (2 * k + 3) ≤ (2 * p) ^ 2 * E * L ^ 2) : b < L * g := by
  have hk₀ : 0 < (k : ℝ) := by exact_mod_cast hk
  have hw := mul_lt_mul_of_pos_right (central_wallis_strict_upper k)
    (show 0 < 64 * (k : ℝ) * (v ^ k) ^ 2 * v ^ 3 * E by positivity)
  have hpow : (4 * v) ^ (2 * k + 3) = 64 * (4 ^ k : ℝ) ^ 2 * (v ^ k) ^ 2 * v ^ 3 := by
    rw [pow_add, show 2 * k = k * 2 by omega, pow_mul, mul_pow]
    ring
  rw [hpow] at he
  have he' := mul_le_mul_of_nonneg_right he (show 0 ≤ (k : ℝ) * E by positivity)
  conv_rhs at he' => rw [← hg]
  have heq : Real.pi * (k : ℝ) * ((2 * k).choose k : ℝ) ^ 2 *
      (64 * (k : ℝ) * (v ^ k) ^ 2 * v ^ 3 * E) =
      64 * Real.pi * v ^ 3 * E * (p * b) ^ 2 := by rw [hb]; ring
  rw [heq] at hw
  have hcomp : (64 * Real.pi * v ^ 3 * E * p ^ 2) * b ^ 2 <
      (64 * Real.pi * v ^ 3 * E * p ^ 2) * (L * g) ^ 2 := by linarith only [hw, he']
  have hsq := lt_of_mul_lt_mul_left hcomp
    (show 0 ≤ 64 * Real.pi * v ^ 3 * E * p ^ 2 by positivity)
  have hx : 0 ≤ L * g := mul_nonneg hL.le hg₀
  by_contra! hh
  exact (not_le_of_gt hsq) (pow_le_pow_left₀ hx hh 2)

#print axioms Arxiv.«0911.2077».UpperHalf.squared_slope_upper

end Arxiv.«0911.2077».UpperHalf
