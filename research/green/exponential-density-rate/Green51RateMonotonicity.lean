import Green51ExponentialDensityLimit

/-! # Bounds on the limiting dimension and comparison across densities -/

open scoped Pointwise

open Filter Topology
namespace Green51ExponentialDensityRate

theorem normalized_nonneg (h : ℝ) (n : ℕ) : 0≤normalized_dimension h n := by
  unfold normalized_dimension;positivity

theorem normalized_le_one {h : ℝ} (pos : 0≤h) (n : ℕ) : normalized_dimension h n≤1 := by
  by_cases zero : n=0
  · simp [zero,normalized_dimension]
  unfold normalized_dimension
  apply (div_le_iff₀ (show (0:ℝ)<n by exact_mod_cast Nat.pos_of_ne_zero zero)).mpr
  simpa using (show (Green51.guaranteedMaxCosetDim n (weight h n):ℝ)≤n by exact_mod_cast dimension_bound n (weight_le_one pos n))

theorem rate_between {h : ℝ} (pos : 0≤h) : 0≤dimension_rate h ∧ dimension_rate h≤1 := by
  exact ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (rate_limit pos) (normalized_nonneg h),
    le_of_tendsto_of_tendsto' (rate_limit pos) tendsto_const_nhds (normalized_le_one pos)⟩

theorem rate_antitone {g h : ℝ} (pos : 0≤g) (le : g≤h) : dimension_rate h≤dimension_rate g := by
  apply le_of_tendsto_of_tendsto' (rate_limit (pos.trans le)) (rate_limit pos)
  intro n
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast monotone_density (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg le) (Nat.cast_nonneg n))) (weight_le_one pos n)

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.normalized_nonneg
#print axioms Green51ExponentialDensityRate.normalized_le_one
#print axioms Green51ExponentialDensityRate.rate_between
#print axioms Green51ExponentialDensityRate.rate_antitone
