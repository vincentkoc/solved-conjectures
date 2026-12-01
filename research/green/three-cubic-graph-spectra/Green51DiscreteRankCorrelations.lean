import Green51TripleCubicWordMeasures

/-! # isolating each finite dyadic correlation -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51TripleCubicSpectra

theorem dyadic_limit (a : ℕ → ℕ) (t : ℕ) :
    Tendsto (fun n => 1/(2:ℝ)^(a n)) atTop (𝓝 (1/(2:ℝ)^t)) ↔ ∀ᶠ n in atTop,a n=t := by
  constructor
  · intro lim
    have low : 1/(2:ℝ)^(t+1)<1/(2:ℝ)^t := by
      apply one_div_lt_one_div_of_lt (by positivity)
      rw [pow_succ]
      linarith [show (0:ℝ)<2^t by positivity]
    have high : 1/(2:ℝ)^t<2/(2:ℝ)^t := by
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
    filter_upwards [lim.eventually_const_lt low,lim.eventually_lt_const high] with n l h
    by_contra bad
    rcases lt_or_gt_of_ne bad with small|large
    · have pow : (2:ℝ)^(a n+1) ≤ 2^t := pow_le_pow_right₀ (by norm_num) small
      rw [pow_succ] at pow
      have bound : 2/(2:ℝ)^t ≤ 1/(2:ℝ)^(a n) :=
        (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
      exact (not_lt_of_ge bound) h
    · have bound : 1/(2:ℝ)^(a n) ≤ 1/(2:ℝ)^(t+1) := by
        apply one_div_le_one_div_of_le (by positivity)
        exact pow_le_pow_right₀ (by norm_num) large
      exact (not_lt_of_ge bound) l
  · intro stable
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [stable] with n eq
    rw [eq]

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.dyadic_limit
