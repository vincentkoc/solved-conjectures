import Mathlib

/-! # An exponential lower bound for the cost of one omitted-direction extension -/

open scoped Pointwise

open Real
namespace Green51BalancedOmissions

theorem one_step_lower {N r j D : ℝ} (hj : 0 ≤ j) (hr : 0 ≤ r) (dp : 0 < D)
    (space : D ≤ N-(r+1)*j) :
    exp (-(r*j/D)) ≤ (N-(r+1)*j)/(N-j) := by
  have a : 0 < N-(r+1)*j := dp.trans_le space
  have b : 0 < N-j := by nlinarith only [a,mul_nonneg hj hr]
  have h := one_sub_inv_le_log_of_pos (div_pos a b)
  have compare := div_le_div_of_nonneg_left (mul_nonneg hr hj) dp space
  have eq : 1-((N-(r+1)*j)/(N-j))⁻¹= -(r*j/(N-(r+1)*j)) := by
    rw [inv_div,←neg_div]
    apply (eq_div_iff a.ne').mpr
    rw [sub_mul,div_mul_cancel₀ _ a.ne']
    ring
  rw [eq] at h
  exact (le_log_iff_exp_le (div_pos a b)).mp (by linarith only [h,compare])

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.one_step_lower
