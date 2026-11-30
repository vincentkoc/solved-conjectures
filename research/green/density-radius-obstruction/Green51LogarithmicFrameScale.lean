import Green51FrameBudgetGrowth
import Green51GaussianRadiusExcess

/-! # Uniform Hamming radius control for a logarithmic number of frames -/

open scoped Pointwise

open Filter Topology Green53SyndromeRelationSampling
namespace Green51DensityRadiusBound

theorem scale_sqrt {n K : ℕ} (hn : 0<n) (hk : 0<K) (lim : (K:ℝ)≤Real.log n/2000) :
    2*(relation_scale K 16:ℝ)≤Real.sqrt n := by
  have bound : (relation_scale K 16:ℝ) ≤ (2:ℝ)^(300*(K+1)) := by exact_mod_cast scale_exponential K
  apply (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)).trans
  have npos : (0:ℝ)<n := by exact_mod_cast hn
  apply (Real.log_le_log_iff (by positivity) (Real.sqrt_pos.mpr npos)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_sqrt npos.le]
  have two : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have one : (1:ℝ)≤K := by exact_mod_cast hk
  push_cast
  nlinarith only [lim,two,one,mul_le_mul_of_nonneg_left two (show 0≤300*((K:ℝ)+1) by positivity)]

theorem gaussian_schedule {n K : ℕ} (hn : 4≤n) (hk : 0<K) (lim : (K:ℝ)≤Real.log n/2000) :
    relation_scale K 16*normal_excess 1 n≤n := by
  have rt : 2≤Real.sqrt n := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)).mpr (by exact_mod_cast hn)
  have sup : (normal_excess 1 n:ℝ)≤2*Real.sqrt n := by linarith only [(excess_bounds (by norm_num : (0:ℝ)≤1) n).2,rt]
  have cost := scale_sqrt (by omega : 0<n) hk lim
  have joint := mul_le_mul_of_nonneg_left sup (Nat.cast_nonneg (relation_scale K 16))
  have mult := mul_le_mul_of_nonneg_right cost (Real.sqrt_nonneg n)
  have final : (relation_scale K 16:ℝ)*normal_excess 1 n≤n := by nlinarith only [joint,mult,Real.sq_sqrt (Nat.cast_nonneg n)]
  exact_mod_cast final

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.scale_sqrt
#print axioms Green51DensityRadiusBound.gaussian_schedule
