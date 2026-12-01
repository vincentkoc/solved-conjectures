import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A fixed linear lower bound for the logarithm of the primorial above 96. -/

set_option pp.fullNames true

open Filter Real
namespace Buchi.ConicWindow

theorem eventual_theta : ∀ᶠ n : ℕ in atTop,
    (n:ℝ)/8 ≤ Chebyshev.theta n - Chebyshev.theta 96 := by
  have small := (isLittleO_log_rpow_atTop (r:=(1/2:ℝ)) (by norm_num)).bound
    (show (0:ℝ) < 1/16 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually small,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (max 16 (8 * Chebyshev.theta 96)))] with n hn hlarge
  have hn16 : (16:ℝ) ≤ n := le_trans (le_max_left _ _) hlarge
  have shift := le_trans (le_max_right _ _) hlarge
  have hpos : (0:ℝ) < n := by linarith
  have hone : (1:ℝ) ≤ n := by linarith
  change ‖log (n:ℝ)‖ ≤ 1/16 * ‖(n:ℝ)^(1/2:ℝ)‖ at hn
  rw [←sqrt_eq_rpow,Real.norm_eq_abs,abs_of_nonneg (log_nonneg hone),
    Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at hn
  have sq := Real.sq_sqrt hpos.le
  have sr : √(n:ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨hpos.le,by nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hone)]⟩
  have succ := log_le_log (by positivity : (0:ℝ)<n+1)
    (show (n:ℝ)+1 ≤ 2*n by linarith)
  rw [log_mul (by norm_num) hpos.ne'] at succ
  have upper := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have lower := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at lower
  norm_num at lower
  have err : 2*√(n:ℝ)*log n ≤ (n:ℝ)/8 := by
    nlinarith only [mul_le_mul_of_nonneg_left hn (sqrt_nonneg (n:ℝ)),sq]
  nlinarith only [Chebyshev.theta_ge n,err,succ,hn,sr,upper,hn16,shift,
    mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ log 2 by linarith) hpos.le]

#print axioms Buchi.ConicWindow.eventual_theta

end Buchi.ConicWindow
