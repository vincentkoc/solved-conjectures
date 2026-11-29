import Erdos478PolynomialForecastTolerance
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A numerical obstruction for one forecast per unit of gap cutoff -/

namespace Erdos478.CollisionPatterns
open Finset Real
noncomputable section

theorem linear_poisson_value : poissonBelow (1/2) 2 =
    (1/2:ℝ)^(1/3:ℝ)*(1+log 2/3) := by
  simp [poissonBelow,poissonLevel,intensity,sum_range_succ]
  ring

/-- A rational upper certificate for the first boundary case with linear list size. -/
theorem linear_poisson_bound : poissonBelow (1/2) 2 < 1-229/10000 := by
  let u := (1/2:ℝ)^(1/3:ℝ)
  have cube : u^3=1/2 := by
    dsimp only [u]
    rw [← rpow_natCast,← rpow_mul (by norm_num : (0:ℝ)≤1/2)]
    norm_num
  have root : u<793701/1000000 := by
    by_contra! h
    have le := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤793701/1000000) h 3
    rw [cube] at le
    norm_num at le
  have upper : 1+log 2/3 < 1+0.693148/3 := by linarith only [log_two_lt_d9]
  have positive : 0≤1+log 2/3 := by positivity
  have prod := mul_le_mul root.le upper.le positive (by norm_num)
  rw [linear_poisson_value]
  change u*(1+log 2/3)<_
  linarith only [prod]

#print axioms linear_poisson_value
#print axioms linear_poisson_bound
end
end Erdos478.CollisionPatterns
