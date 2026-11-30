import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Logarithmic thresholds for a hidden half-space sample -/

open scoped Pointwise

namespace Green51HiddenFlatSampling
open Real

theorem large_count {Q z v δ : ℝ} (population : 1≤ Q) (nz : 0≤ z) (ep : 0<δ)
    (bound : 0< z → 4*v^2≤(Q-1)/z)
    (h : log Q+log (1+1/δ^2)< log (1+z)) : 0< z ∧ v≤δ := by
  have qp : 0< Q := lt_of_lt_of_le zero_lt_one population
  have dp : 0<δ^2 := sq_pos_of_pos ep
  rw [←log_mul qp.ne' (show 1+1/δ^2≠0 by positivity),
    log_lt_log_iff (mul_pos qp (by positivity)) (by positivity)] at h
  have ratio : Q/δ^2< z := by rw [mul_add,mul_one,mul_one_div] at h; linarith
  have zp : 0< z := lt_trans (div_pos qp dp) ratio
  have prod := (div_lt_iff₀ dp).mp ratio
  have b := (bound zp).trans ((div_le_iff₀ zp).mpr (show Q-1≤δ^2*z by linarith [mul_comm z (δ^2)]))
  exact ⟨zp,by nlinarith [sq_nonneg v]⟩

theorem small_distance {Q z v δ : ℝ} (population : 0< Q) (nz : 0≤ z) (ltone : δ<1)
    (bound : 1-z/Q≤ v) (h : v≤δ) : log Q+log (1-δ)< log (1+z) := by
  have a : 1-δ≤ z/Q := by linarith
  have bz := (le_div_iff₀ population).mp a
  rw [←log_mul population.ne' (sub_pos.mpr ltone).ne',
    log_lt_log_iff (mul_pos population (sub_pos.mpr ltone)) (by positivity)]
  linarith [mul_comm Q (1-δ)]

end Green51HiddenFlatSampling

#print axioms Green51HiddenFlatSampling.large_count
#print axioms Green51HiddenFlatSampling.small_distance
