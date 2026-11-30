import Green51PolynomialVacancyBudgets

/-! # Square-root separation of the mean and the ambient dimension -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter
open scoped Topology

def dimension (n : ℕ) : ℝ := (n:ℝ)+2

theorem dimension_grows : Tendsto dimension atTop atTop :=
  tendsto_atTop_add_const_right atTop 2 (tendsto_natCast_atTop_atTop (R:=ℝ))

theorem relative_mean {L : ℕ → ℝ} {x : ℝ}
    (center : Tendsto (fun n => (L n-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x)) :
    Tendsto (fun n => L n/dimension n) atTop (𝓝 1) := by
  have a := center.div_atTop (Real.tendsto_sqrt_atTop.comp dimension_grows)
  have h := a.add_const (1:ℝ)
  rw [zero_add] at h
  apply h.congr'
  apply Filter.Eventually.of_forall
  intro n
  have pos : 0< dimension n := by unfold dimension;positivity
  change (_/_/Real.sqrt (dimension n))+1=_
  rw [div_div,←sq,Real.sq_sqrt pos.le]
  field_simp
  ring

theorem mean_grows {L : ℕ → ℝ} {x : ℝ}
    (center : Tendsto (fun n => (L n-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x)) :
    Tendsto L atTop atTop := by
  apply ((relative_mean center).pos_mul_atTop zero_lt_one dimension_grows).congr'
  apply Filter.Eventually.of_forall
  intro n
  have pos : 0< dimension n := by unfold dimension;positivity
  exact div_mul_cancel₀ _ pos.ne'

theorem shifted_scale {L : ℕ → ℝ} {x : ℝ}
    (center : Tendsto (fun n => (L n-dimension n)/Real.sqrt (dimension n)) atTop (𝓝 x))
    (t : ℕ) :
    Tendsto (fun n => ((Real.sqrt (L n))^2-(dimension n+t))/Real.sqrt (L n)) atTop (𝓝 x) := by
  have grow := mean_grows center
  have ratio := Real.continuous_sqrt.continuousAt.tendsto.comp (relative_mean center)
  rw [Real.sqrt_one] at ratio
  have small : Tendsto (fun n => (t:ℝ)/Real.sqrt (dimension n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp dimension_grows)
  have h := (center.sub small).div ratio (by norm_num : (1:ℝ)≠0)
  rw [sub_zero,div_one] at h
  apply h.congr'
  filter_upwards [grow.eventually_gt_atTop 0] with n pos
  have dp : 0< dimension n := by unfold dimension;positivity
  have ds := (Real.sqrt_pos.mpr dp).ne'
  have ls := (Real.sqrt_pos.mpr pos).ne'
  change (_/_-_/_) / Real.sqrt (L n/dimension n)=_
  rw [Real.sq_sqrt pos.le,Real.sqrt_div pos.le]
  field_simp
  ring

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.dimension_grows
#print axioms Green51GaussianPlaneWindow.relative_mean
#print axioms Green51GaussianPlaneWindow.mean_grows
#print axioms Green51GaussianPlaneWindow.shifted_scale
