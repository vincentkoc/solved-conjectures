import Green51CriticalVacancyScale
import Mathlib.Analysis.Complex.Exponential

/-! # Linearization on the logarithmic scale of the vacancy mean -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter Real
open scoped Topology

theorem log_cell_error {y : ℝ} (lo : 0≤ y) (hi : y≤1/2) :
    |log (1-y)+y|≤2*y^2 := by
  have pos : 0<1-y := by linarith
  have upper := log_le_sub_one_of_pos pos
  have lower := one_sub_inv_le_log_of_pos pos
  have cmp : (1-y)⁻¹≤1+y+2*y^2 := by
    rw [inv_le_iff_one_le_mul₀ pos]
    nlinarith [mul_nonneg (sq_nonneg y) (show 0≤1-2*y by linarith)]
  rw [abs_of_nonpos (by linarith)]
  linarith

theorem exponential_scale {z : ℕ → ℝ} {x : ℝ}
    (given : Tendsto (fun n => sqrt (dimension n)*z n) atTop (𝓝 x)) :
    Tendsto (fun n => sqrt (dimension n)*(exp (z n)-1)) atTop (𝓝 x) := by
  let s (n : ℕ) := sqrt (dimension n)
  have sp (n : ℕ) : 0< s n := sqrt_pos.mpr (by unfold dimension;positivity)
  have sig : Tendsto s atTop atTop := tendsto_sqrt_atTop.comp dimension_grows
  have zero : Tendsto z atTop (𝓝 0) := by
    apply (given.div_atTop sig).congr'
    exact Filter.Eventually.of_forall fun n => mul_div_cancel_left₀ (z n) (sp n).ne'
  have bound : Tendsto (fun n => s n*z n^2) atTop (𝓝 0) := by
    simpa [sq,mul_assoc] using given.mul zero
  have err : Tendsto (fun n => s n*(exp (z n)-1-z n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ bound
    filter_upwards [zero.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)|<1))] with n sz
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (sp n)]
    exact mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_id_le sz.le) (sp n).le
  have result := given.add err
  rw [add_zero] at result
  apply result.congr'
  exact Filter.Eventually.of_forall fun n => by dsimp [s];ring

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.log_cell_error
#print axioms Green51GaussianPlaneWindow.exponential_scale
