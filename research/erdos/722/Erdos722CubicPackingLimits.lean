import Erdos722CubicTowerPacking
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The limiting overlap scale of the cubic tower -/
namespace Erdos722.BlockRefinements
open Real Filter
open scoped Topology
noncomputable section

theorem gap_tends_zero : Tendsto gapParameter atTop (𝓝 0) := by
  have x := tendsto_self_mul_const_pow_of_abs_lt_one (r:=(4:ℝ)⁻¹) (by norm_num)
  have r : Tendsto (fun d : ℕ => (d:ℝ)/(4:ℝ)^d) atTop (𝓝 0) := by simpa only [div_eq_mul_inv,inv_pow] using x
  change Tendsto (fun d : ℕ => 4*sqrt ((d:ℝ)/(4:ℝ)^d)) atTop (𝓝 0)
  simpa only [Function.comp_apply,Real.sqrt_zero,mul_zero] using
    (tendsto_const_nhds (x:=(4:ℝ))).mul (Real.continuous_sqrt.continuousAt.tendsto.comp r)

theorem scaled_overlap_limit :
    Tendsto (fun d : ℕ => ((4:ℝ)^d)^2*relativeThreshold d) atTop (𝓝 2) := by
  have qp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)
  have ratio (c : ℝ) : Tendsto (fun d : ℕ => c/(4:ℝ)^d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop qp
  have factor (c : ℝ) : Tendsto (fun d : ℕ => 1-c/(4:ℝ)^d) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub (ratio c)
  have den := (factor 2).mul (factor 3)
  have top := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(2:ℝ))).mul gap_tends_zero)
  have result := top.mul ((tendsto_const_nhds (x:=(2:ℝ))).div den (by norm_num))
  simp only [mul_zero,add_zero,one_mul,div_one] at result
  apply result.congr'
  filter_upwards [qp.eventually_gt_atTop 3] with d hd
  let q := (4:ℝ)^d
  have p : 0<q := by change 0<(4:ℝ)^d;positivity
  have p2 : q-2≠0 := by change (4:ℝ)^d-2≠0;linarith
  have p3 : q-3≠0 := by change (4:ℝ)^d-3≠0;linarith
  change (1+2*gapParameter d)*(2/((1-2/q)*(1-3/q)))=q^2*((1+2*gapParameter d)*(2/((q-2)*(q-3))))
  rw [show 1-2/q=(q-2)/q by field_simp,show 1-3/q=(q-3)/q by field_simp]
  field_simp

theorem vanishing_overlap : Tendsto relativeThreshold atTop (𝓝 0) := by
  have top := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)
  have den : Tendsto (fun d : ℕ => ((4:ℝ)^d)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2≠0)).comp top
  apply (scaled_overlap_limit.div_atTop den).congr
  intro d
  field_simp

/-- The same scale written directly in terms of the number of points, without fractional powers. -/
theorem order_scale_cube :
    Tendsto (fun d : ℕ => ((((4:ℝ)^d)^3+1)^2)*(relativeThreshold d)^3) atTop (𝓝 8) := by
  have top := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<4)
  have cub : Tendsto (fun d : ℕ => ((4:ℝ)^d)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : 3≠0)).comp top
  have shift := (tendsto_const_nhds (x:=(1:ℝ))).add ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop cub)
  have result := (shift.pow 2).mul (scaled_overlap_limit.pow 3)
  norm_num at result
  apply result.congr
  intro d
  field_simp

#print axioms order_scale_cube

#print axioms scaled_overlap_limit
#print axioms vanishing_overlap
end
end Erdos722.BlockRefinements
