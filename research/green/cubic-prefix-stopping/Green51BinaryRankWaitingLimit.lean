import Green51FiniteRankWaitingSum
import Green51DominatedWindowSums

/-! # sum of limiting rank deficits and the binary basis waiting constant -/

open scoped Pointwise

open Filter Finset Green51ConditionalPlaneRanks
open scoped Topology BigOperators

namespace Green51CubicStoppingTimes

theorem finite_tail (b d : ℕ) : |1-finiteProduct b d| ≤ (1/2:ℝ)^b := by
  have anti : Antitone (finiteProduct b) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [product_end]
    exact mul_le_of_le_one_right (product_unit b i).1 (sub_le_self _ (by positivity))
  have lower : rankLimit b ≤ finiteProduct b d :=
    le_of_tendsto (product_limit b) ((eventually_ge_atTop d).mono (fun _ h => anti h))
  rw [abs_of_nonneg (sub_nonneg.mpr (product_unit b d).2)]
  exact (sub_le_sub_left lower 1).trans (first_factor_bounds b).2

noncomputable def waitingWeight (i : ℕ) : ℝ := 1/((2:ℝ)^(i+1)-1)

theorem weight_pos (i : ℕ) : 0 < waitingWeight i := by
  unfold waitingWeight
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))

theorem weight_bound (i : ℕ) : waitingWeight i ≤ (1/2:ℝ)^i := by
  rw [waitingWeight,one_div_pow]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  linarith only [show 1 ≤ (2:ℝ)^i from one_le_pow₀ (by norm_num)]

theorem rank_waiting_mean :
    (∑' b : ℕ,(1-rankLimit b))=∑' i : ℕ,waitingWeight i := by
  have geo := summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)
  have lhs := diagonal_sums (f := fun j k => 1-finiteProduct k j) 1 geo
    (fun k => (tendsto_const_nhds (x := (1:ℝ))).sub (product_limit k)) (fun j k => finite_tail k j)
  have step (i : ℕ) : Tendsto (fun j => finiteProduct j (i+1)) atTop (𝓝 1) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) _ (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : (1/2:ℝ)<1))
    intro j
    rw [dist_comm,Real.dist_eq]
    exact finite_tail j (i+1)
  have rhs := diagonal_sums (f := fun j k => finiteProduct j (k+1)*waitingWeight k) 0 geo
    (g := waitingWeight) (fun k => by simpa only [one_mul] using (step k).mul_const (waitingWeight k))
    (fun j k => by
      rw [abs_of_nonneg (mul_nonneg (product_unit j (k+1)).1 (weight_pos k).le)]
      exact (mul_le_of_le_one_left (weight_pos k).le (product_unit j (k+1)).2).trans (weight_bound k))
  apply tendsto_nhds_unique lhs
  apply rhs.congr
  intro j
  simpa only [Nat.add_zero,waitingWeight,mul_one_div] using (finite_delay j j).symm

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.finite_tail
#print axioms Green51CubicStoppingTimes.waitingWeight
#print axioms Green51CubicStoppingTimes.weight_pos
#print axioms Green51CubicStoppingTimes.weight_bound
#print axioms Green51CubicStoppingTimes.rank_waiting_mean
