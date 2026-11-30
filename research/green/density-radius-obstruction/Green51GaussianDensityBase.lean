import Green51NormalHammingTail

/-! # A fixed positive Gaussian tail and a density threshold -/

open scoped Pointwise

open Filter Topology MeasureTheory ProbabilityTheory
namespace Green51DensityRadiusBound
open scoped Classical NNReal

theorem tail_pos (z : ℝ) : 0<normal_tail z := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro zero
  have impossible := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0)≠0) zero
  simpa only [Real.volume_Iio,ENNReal.top_ne_zero] using impossible

noncomputable def density_base : ℝ := min (1/2) (normal_tail 1/2)

theorem base_pos : 0<density_base := lt_min (by norm_num) (half_pos (tail_pos 1))
theorem base_lt_one : density_base<1 := (min_le_left _ _).trans_lt (by norm_num)
theorem base_lt_tail : density_base<normal_tail 1 := (min_le_right _ _).trans_lt (half_lt_self (tail_pos 1))

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.tail_pos
#print axioms Green51DensityRadiusBound.density_base
#print axioms Green51DensityRadiusBound.base_pos
#print axioms Green51DensityRadiusBound.base_lt_one
#print axioms Green51DensityRadiusBound.base_lt_tail
