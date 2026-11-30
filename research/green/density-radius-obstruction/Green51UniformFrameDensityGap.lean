import Green51LogarithmicFrameScale
import Green51GaussianDensityBase

/-! # Obstructing all frame budgets up to a fixed multiple of log n -/

open scoped Pointwise

open Filter Topology Green53SyndromeRelationSampling
namespace Green51DensityRadiusBound

theorem uniform_frame_gap : ∀ᶠ n : ℕ in atTop,∀ K : ℕ,0<K → (K:ℝ)≤Real.log n/2000 →
    ∀ α : ℝ,α≤density_base^K → ((K:ℝ)/2)*Real.sqrt n≤((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by
  have tail := (tendsto_order.mp (radius_frequency (by norm_num : (0:ℝ)≤1))).1 density_base base_lt_tail
  have large := tendsto_atTop.mp (excess_growth (by norm_num : (0:ℝ)<1)) 289
  filter_upwards [tail,large,eventually_ge_atTop 4] with n enough length dim
  intro K pos cap α density
  have mass := density.trans (pow_le_pow_left₀ base_pos.le enough.le K)
  have nat := finite_density_gap pos length (normal_equation (by norm_num : (0:ℝ)≤1) n) (gaussian_schedule dim pos cap) mass
  have real : (K:ℝ)*normal_excess 1 n≤2*((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by exact_mod_cast nat
  have low : Real.sqrt n≤normal_excess 1 n := by simpa using (excess_bounds (by norm_num : (0:ℝ)≤1) n).1.le
  linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg K), real]

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.uniform_frame_gap
