import Green51GraphExpectationPowers
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # The logarithmic slope of the expected graph count -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real

noncomputable def slope (r : ℕ) : ℝ := (r:ℝ)*log 2/(-log (clear r))

theorem log_clear_neg {r : ℕ} (h : 0< r) : log (clear r)<0 := by
  apply log_neg (clear_pos h)
  unfold clear
  linarith [show (0:ℝ)<1/2^r by positivity]

theorem slope_pos {r : ℕ} (h : 0< r) : 0< slope r :=
  div_pos (mul_pos (by exact_mod_cast h) (log_pos (by norm_num))) (neg_pos.mpr (log_clear_neg h))

theorem mean_exponential (n k : ℕ) {r : ℕ} (h : 0< r) :
    graphMean n r k=exp (((k:ℝ)-slope r*n)*log (clear r)) := by
  have gp := expected_pos n k h
  have nz := (log_clear_neg h).ne
  rw [←exp_log gp]
  congr 1
  rw [graphMean,log_mul (by positivity) (pow_ne_zero _ (clear_pos h).ne'),log_pow,log_pow]
  push_cast
  unfold slope
  field_simp
  ring

theorem slope_one : slope 1=1 := by
  have h : clear 1=2⁻¹ := by norm_num [clear]
  simp [slope,h,Real.log_inv,(Real.log_pos (by norm_num : 1<(2:ℝ))).ne']

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.slope_pos
#print axioms Green51FixedCodimensionFlats.log_clear_neg
#print axioms Green51FixedCodimensionFlats.mean_exponential
#print axioms Green51FixedCodimensionFlats.slope_one
