import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

noncomputable def perturb (h : ℕ) : ℝ := (h : ℝ)^(-(1/4 : ℝ))

theorem perturb_pos {h : ℕ} (hh : 0 < h) : 0 < perturb h :=
  Real.rpow_pos_of_pos (by exact_mod_cast hh) _

theorem perturb_small (h : ℕ → ℕ) (grow : Tendsto h atTop atTop) :
    Tendsto (fun n => perturb (h n)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (show 0 < (1/4:ℝ) by norm_num)).comp (tendsto_natCast_atTop_atTop.comp grow)

theorem perturb_budget (h : ℕ) (pos : 0 < h) : perturb h ^ 2 * h = (h : ℝ)^(1/2:ℝ) := by
  have ph : 0 < (h : ℝ) := by exact_mod_cast pos
  rw [perturb,←Real.rpow_two,←Real.rpow_mul ph.le]
  nth_rw 2 [←Real.rpow_one (h : ℝ)]
  rw [←Real.rpow_add ph]
  norm_num

theorem perturb_error (h : ℕ → ℕ) (grow : Tendsto h atTop atTop) :
    Tendsto (fun n => 2/(perturb (h n)^2*h n)) atTop (𝓝 0) := by
  have rate := ((tendsto_rpow_atTop (show 0 < (1/2:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp grow)).const_div_atTop 2
  apply rate.congr'
  filter_upwards [grow.eventually_gt_atTop 0] with n hn
  rw [perturb_budget _ hn]
  rfl

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.perturb_budget
#print axioms Erdos478.FiberLogSurvival.perturb_error
