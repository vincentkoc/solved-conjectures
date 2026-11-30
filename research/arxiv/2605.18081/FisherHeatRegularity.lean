import FisherHeatMass

/-! Differentiability under the original heat integral. A uniform bound for the
Gaussian derivative needs only the mass of the initial density. -/

open MeasureTheory Real Filter
open scoped Topology

namespace Arxiv.«2605.18081».GaussianPadding

private noncomputable def dc (d : ℕ) (t : ℝ) (w : E d) : E d →L[ℝ] ℝ :=
  ((2*π*t)^(-(d:ℝ)/2) * exp (-(2*t)⁻¹*‖w‖^2) * (-(2*t)⁻¹) * 2) • innerSL ℝ w

private theorem dkernel {d : ℕ} (t : ℝ) (x y : E d) :
    HasFDerivAt (fun z => kernel d t z y) (dc d t (x-y)) x := by
  have sq : HasFDerivAt (fun w : E d => ‖w‖^2) ((2:ℝ) • innerSL ℝ (x-y)) (x-y) := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq (x-y)).hasFDerivAt
  have H := ((sq.const_smul (-(2*t)⁻¹)).exp.const_smul
    ((2*π*t)^(-(d:ℝ)/2))).comp x (hasFDerivAt_sub_const (𝕜 := ℝ) y)
  simpa only [dc, kernel, smul_smul, ContinuousLinearMap.comp_id, Function.comp_def,
    Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, neg_mul, mul_neg, mul_assoc, mul_left_comm, mul_comm] using H

private theorem radial_bound {t : ℝ} (ht : 0 < t) (r : ℝ) :
    exp (-(2*t)⁻¹*r^2)*r ≤ 1+2*t := by
  let b := (2*t)⁻¹*r^2
  have b0 : 0≤b := by dsimp [b]; positivity
  have eb := add_one_le_exp b
  have rsmall : r ≤ 1+r^2 := by nlinarith [sq_nonneg (r-1)]
  have prod : 2*t*b=r^2 := by dsimp [b]; field_simp
  rw [neg_mul, exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
  change r ≤ (1+2*t)*exp b
  nlinarith [mul_nonneg (show 0 ≤ 2*t by positivity) (sub_nonneg.mpr eb)]

private theorem dc_bound {d : ℕ} {t : ℝ} (ht : 0 < t) (w : E d) :
    ‖dc d t w‖ ≤ ((2*π*t)^(-(d:ℝ)/2)*(2*t)⁻¹*2)*(1+2*t) := by
  let C := (2*π*t)^(-(d:ℝ)/2)
  have C0 : 0≤C := by dsimp [C]; positivity
  rw [dc, norm_smul, innerSL_apply_norm]
  change ‖C * exp (-(2*t)⁻¹*‖w‖^2) * (-(2*t)⁻¹) * 2‖*‖w‖ ≤ _
  have hn : C * exp (-(2*t)⁻¹*‖w‖^2) * (-(2*t)⁻¹) * 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp; positivity)) (by norm_num)
  rw [Real.norm_eq_abs, abs_of_nonpos hn]
  calc
    _ = (C*(2*t)⁻¹*2)*(exp (-(2*t)⁻¹*‖w‖^2)*‖w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (radial_bound ht _) (by positivity)

theorem differentiable_heat {d : ℕ} {f : E d → ℝ} (cf : Continuous f)
    (pf : ∀ x, 0 < f x) (fi : Integrable f) {t : ℝ} (ht : 0 < t) :
    Differentiable ℝ (heatFlow f t) := by
  let H (x y : E d) := f y*kernel d t x y
  let D (x y : E d) := f y • dc d t (x-y)
  let B := (2*π*t)^(-(d:ℝ)/2)*(2*t)⁻¹*2*(1+2*t)
  intro x
  have der (u y : E d) : HasFDerivAt (fun z => H z y) (D u y) u :=
    (dkernel t u y).const_smul (f y)
  apply HasFDerivAt.differentiableAt
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F := H) (F' := D)
    (s := Set.univ) (bound := fun y => f y*B) Filter.univ_mem
  · exact Eventually.of_forall fun u => (integrable_slice cf pf fi ht u).aestronglyMeasurable
  · exact integrable_slice cf pf fi ht x
  · have hD : Continuous (D x) := by unfold D dc; fun_prop
    exact hD.aestronglyMeasurable
  · filter_upwards with y u _
    change ‖f y • dc d t (u-y)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (pf y).le]
    exact mul_le_mul_of_nonneg_left (dc_bound ht _) (pf y).le
  · exact fi.mul_const B
  · exact Eventually.of_forall fun y u _ => der u y

#print axioms Arxiv.«2605.18081».GaussianPadding.differentiable_heat

end Arxiv.«2605.18081».GaussianPadding
