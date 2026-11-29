import Erdos722QuadraticMatchingPacking
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The quadratic subline threshold on the scale of the design order -/
namespace Erdos722.BlockRefinements
open Real Filter
open scoped Topology
noncomputable section

private theorem quadratic_threshold_formula (d : ℕ) :
    quadraticOverlap d=4096*d/(16:ℝ)^d := by
  unfold quadraticOverlap
  push_cast
  rw [←pow_mul,pow_mul']
  norm_num

/-- The denominator is the order minus one, so this is an exact logarithmic expression. -/
theorem quadratic_order_formula (d : ℕ) : quadraticOverlap d =
    (4096/log 16)*log ((16:ℝ)^d)/(16:ℝ)^d := by
  rw [quadratic_threshold_formula,log_pow]
  field_simp [(log_pos (by norm_num : (1:ℝ)<16)).ne']

/-- Multiplying by the order and dividing by the base-four tower exponent tends to 4096. -/
theorem normalized_quadratic_overlap :
    Tendsto (fun d : ℕ => (((4^d)^2+1:ℕ):ℝ)*quadraticOverlap d/d) atTop (𝓝 4096) := by
  have inv : Tendsto (fun d : ℕ => 1/(16:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have lim : Tendsto (fun d : ℕ => 4096*(1+1/(16:ℝ)^d)) atTop (𝓝 4096) := by
    simpa only [add_zero,mul_one] using
      (tendsto_const_nhds (x:=(4096:ℝ))).mul ((tendsto_const_nhds (x:=(1:ℝ))).add inv)
  apply lim.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  rw [quadratic_threshold_formula]
  have pos : (d:ℝ)≠0 := by exact_mod_cast (by omega : d≠0)
  push_cast
  have eq : ((4:ℝ)^d)^2=16^d := by rw [←pow_mul,pow_mul'];norm_num
  rw [eq]
  field_simp

/-- On the comparison scale where the cubic tower tends to eight, the quadratic tower tends to zero. -/
theorem quadratic_order_overlap_cube :
    Tendsto (fun d : ℕ => ((((4^d)^2+1:ℕ):ℝ)^2)*(quadraticOverlap d)^3) atTop (𝓝 0) := by
  have dec := tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<16)
  have inv : Tendsto (fun d : ℕ => 1/(16:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have lim := ((tendsto_const_nhds (x:=(4096:ℝ)^3)).mul dec).mul
    (((tendsto_const_nhds (x:=(1:ℝ))).add inv).pow 2)
  simp only [mul_zero,zero_mul] at lim
  apply lim.congr'
  filter_upwards with d
  rw [quadratic_threshold_formula]
  push_cast
  have eq : ((4:ℝ)^d)^2=16^d := by rw [←pow_mul,pow_mul'];norm_num
  rw [eq]
  field_simp

#print axioms quadratic_order_formula
#print axioms normalized_quadratic_overlap
#print axioms quadratic_order_overlap_cube
end
end Erdos722.BlockRefinements
