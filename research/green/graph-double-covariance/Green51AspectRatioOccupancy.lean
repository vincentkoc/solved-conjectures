import Green51CovarianceParameters
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! # Limit of one output-avoidance probability for a moving pair of orders -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51GraphDoubleCovariance

theorem log_bounds {q : ℝ} (h : 1<q) :
    -(q/(q-1))≤q*Real.log ((q-1)/q) ∧ q*Real.log ((q-1)/q)≤-1 := by
  have qq : 0<q := by linarith
  have y : 0<q-1 := by linarith
  have p := div_pos y qq
  have a := Real.log_le_sub_one_of_pos p
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [Real.log_inv] at b
  rw [show ((q-1)/q)⁻¹-1=1/(q-1) by field_simp;ring] at b
  rw [show (q-1)/q-1= -(1/q) by field_simp;ring] at a
  refine ⟨?_,?_⟩
  · have v := mul_le_mul_of_nonneg_left b qq.le
    rw [mul_neg,←mul_div_assoc,mul_one] at v
    linarith
  · have v := mul_le_mul_of_nonneg_left a qq.le
    simpa [qq.ne'] using v

theorem log_scale {q : ℕ→ℝ} (grow : Tendsto q atTop atTop) :
    Tendsto (fun i => q i*Real.log ((q i-1)/q i)) atTop (𝓝 (-1)) := by
  have w : Tendsto (fun i => (q i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grow
  have z := ((tendsto_const_nhds (x:=(1:ℝ))).sub w).inv₀ (by norm_num)
  have lo : Tendsto (fun i => -(q i/(q i-1))) atTop (𝓝 (-1)) := by
    apply (show Tendsto (fun i => -((1-(q i)⁻¹)⁻¹)) atTop (𝓝 (-1)) by simpa using z.neg).congr'
    filter_upwards [grow.eventually_gt_atTop 1] with i hi
    congr 1
    field_simp [show q i≠0 by linarith,show q i-1≠0 by linarith]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  · filter_upwards [grow.eventually_gt_atTop 1] with i h;exact (log_bounds h).1
  · filter_upwards [grow.eventually_gt_atTop 1] with i h;exact (log_bounds h).2

theorem one_aspect {q : ℕ→ℝ} {r : ℕ→ℕ} {ρ : ℝ} (grow : Tendsto q atTop atTop)
    (mass : Tendsto (fun i => (r i:ℝ)/q i) atTop (𝓝 ρ)) :
    Tendsto (fun i => one_miss (q i) (r i)) atTop (𝓝 (Real.exp (-2*ρ))) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x:=(2:ℝ))).mul mass).mul (log_scale grow))
  apply (show Tendsto (fun i => Real.exp (2*((r i:ℝ)/q i)*(q i*Real.log ((q i-1)/q i)))) atTop
      (𝓝 (Real.exp (-2*ρ))) by simpa [Function.comp_def] using h).congr'
  filter_upwards [grow.eventually_gt_atTop 1] with i hi
  have p : 0<(q i-1)/q i := div_pos (by linarith) (by linarith)
  change Real.exp _=_
  rw [show 2*((r i:ℝ)/q i)*(q i*Real.log ((q i-1)/q i))=((2*r i:ℕ):ℝ)*Real.log ((q i-1)/q i) by
    push_cast;field_simp [show q i≠0 by linarith],Real.exp_nat_mul,Real.exp_log p,one_miss]

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.log_bounds
#print axioms Green51GraphDoubleCovariance.log_scale
#print axioms Green51GraphDoubleCovariance.one_aspect
