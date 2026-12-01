import Green51CubicLimitReflection

/-! # the exact centered mean of the reflected critical distribution -/

open scoped Pointwise

open Filter Finset Green51CubicMatrixProfile
open scoped Topology BigOperators

namespace Green51CubicStoppingTimes

theorem even_lower_tail (k : ℕ) : criticalMass k 0 ≤ (1/2:ℝ)^(k+1) := by
  rw [mass_row k 0,pow_zero,one_div_pow]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (mass_unit (k+1) 0).1)

theorem even_neg_summable : Summable (fun k : ℕ => criticalMass k 0) := by
  have h := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
  apply Summable.of_nonneg_of_le (fun k => (mass_unit k 0).1) (fun k => (even_lower_tail k).trans ?_) h
  rw [pow_succ]
  exact mul_le_of_le_one_right (by positivity) (by norm_num)

theorem even_waiting_mean :
    (∑' b : ℕ,(1-criticalMass 0 b))-(∑' b : ℕ,criticalMass (b+1) 0)=1 := by
  have sumneg := even_neg_summable
  have shifted : Summable (fun k : ℕ => 1-criticalMass 0 (k+1)) := by
    simpa only [symmetric_tails] using sumneg
  have sumpos : Summable (fun k : ℕ => 1-criticalMass 0 k) := (summable_nat_add_iff 1).mp shifted
  have pos := sumpos.sum_add_tsum_nat_add 1
  have neg := sumneg.sum_add_tsum_nat_add 1
  simp only [sum_range_one,symmetric_tails] at pos neg
  linarith only [pos,neg]

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.even_lower_tail
#print axioms Green51CubicStoppingTimes.even_neg_summable
#print axioms Green51CubicStoppingTimes.even_waiting_mean
