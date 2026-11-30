import Erdos722NormalizedSubsetCounts

/-! The leading term of the involution bound counts unions of pairs. -/
namespace Erdos722.HigherRegularPacking
open Filter Topology
noncomputable section

theorem half_point_scale : Tendsto (fun v : ℕ => ((v/2:ℕ):ℝ)/v) atTop (𝓝 (1/2)) := by
  have c : Tendsto (fun _ : ℕ => (1/2:ℝ)) atTop (𝓝 (1/2)) := tendsto_const_nhds
  have lim := c.sub (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
  rw [sub_zero] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have hp : (0:ℝ)<v := by exact_mod_cast hv
    have low : (v:ℝ)≤(v/2:ℕ)*2+2 := by exact_mod_cast (show v≤v/2*2+2 by omega)
    change 1/2-1/(v:ℝ)≤((v/2:ℕ):ℝ)/v
    rw [sub_le_iff_le_add,←add_div,le_div_iff₀ hp]
    linarith
  · filter_upwards [eventually_gt_atTop 0] with v hv
    have hp : (0:ℝ)<v := by exact_mod_cast hv
    have high : ((v/2:ℕ):ℝ)*2≤v := by exact_mod_cast (show v/2*2≤v by omega)
    change ((v/2:ℕ):ℝ)/v≤1/2
    rw [div_le_iff₀ hp]
    linarith

theorem normalized_half_choose (j : ℕ) :
    Tendsto (fun v : ℕ => ((v/2).choose j:ℝ)/(v:ℝ)^j) atTop (𝓝 ((1/2:ℝ)^j/j.factorial)) := by
  apply normalized_choose (fun v : ℕ => v/2) _ half_point_scale j
  apply tendsto_atTop.mpr
  intro d
  filter_upwards [eventually_ge_atTop (2*d)] with v h
  exact (by omega : d≤v/2)

#print axioms half_point_scale
#print axioms normalized_half_choose
end
end Erdos722.HigherRegularPacking
