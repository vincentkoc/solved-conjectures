import Green51PowerPerturbationLimits
import Green51RelativeRowCovariance

/-! # Asymptotics of the negative same-row and positive cross-row correlations -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51GraphDoubleCovariance

theorem relative_scale_limits {q : ℕ→ℝ} {r : ℕ→ℕ} {ρ : ℝ} (grow : Tendsto q atTop atTop)
    (ratio : Tendsto (fun i => (r i:ℝ)/q i) atTop (𝓝 ρ)) :
    Tendsto (fun i => (q i-1)*((1-1/(q i-1)^2)^(2*r i)-1)) atTop (𝓝 (-2*ρ)) ∧
    Tendsto (fun i => (q i)^2*((1+1/(q i-1)^3)^(r i)-1)) atTop (𝓝 ρ) := by
  let R := fun i => (r i:ℝ)/q i
  let w := fun i => (q i)⁻¹
  let z := fun i => q i/(q i-1)
  have hr : Tendsto R atTop (𝓝 ρ) := ratio
  have hw : Tendsto w atTop (𝓝 0) := tendsto_inv_atTop_zero.comp grow
  have good := grow.eventually_gt_atTop 1
  have hz : Tendsto z atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).div ((tendsto_const_nhds (x:=(1:ℝ))).sub hw) (by norm_num)
    change Tendsto (fun i => 1/(1-w i)) atTop (𝓝 (1/(1-0))) at h
    apply (show Tendsto (fun i => 1/(1-w i)) atTop (𝓝 1) by simpa only [sub_zero,div_one] using h).congr'
    filter_upwards [good] with i hi
    dsimp [w,z]
    field_simp [show q i≠0 by linarith,show q i-1≠0 by linarith]
  have a : Tendsto (fun i => ((2*r i:ℕ):ℝ)*|-(1/(q i-1)^2)|) atTop (𝓝 0) := by
    apply (show Tendsto (fun i => 2*R i*w i*z i^2) atTop (𝓝 0) by
      simpa using (((tendsto_const_nhds (x:=(2:ℝ))).mul hr).mul hw).mul (hz.pow 2)).congr'
    filter_upwards [good] with i hi
    dsimp [R,w,z]
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤1/(q i-1)^2)]
    push_cast
    field_simp [show q i≠0 by linarith,show q i-1≠0 by linarith]
    <;> ring
  have b : Tendsto (fun i => (q i-1)*((2*r i:ℕ):ℝ)*(-(1/(q i-1)^2))) atTop (𝓝 (-2*ρ)) := by
    apply (show Tendsto (fun i => (-2)*R i*z i) atTop (𝓝 (-2*ρ)) by
      simpa using ((tendsto_const_nhds (x:=(-2:ℝ))).mul hr).mul hz).congr'
    filter_upwards [good] with i hi
    dsimp [R,z];push_cast
    field_simp [show q i≠0 by linarith,show q i-1≠0 by linarith]
    <;> ring
  have c : Tendsto (fun i => (r i:ℝ)*|1/(q i-1)^3|) atTop (𝓝 0) := by
    apply (show Tendsto (fun i => R i*w i^2*z i^3) atTop (𝓝 0) by
      simpa using (hr.mul (hw.pow 2)).mul (hz.pow 3)).congr'
    filter_upwards [good] with i hi
    dsimp [R,w,z]
    have pos : 0<q i-1 := by linarith
    rw [abs_of_nonneg (by positivity : 0≤1/(q i-1)^3)]
    field_simp [show q i≠0 by linarith,show q i-1≠0 by linarith]
    <;> ring
  have d : Tendsto (fun i => (q i)^2*(r i:ℝ)*(1/(q i-1)^3)) atTop (𝓝 ρ) := by
    apply (show Tendsto (fun i => R i*z i^3) atTop (𝓝 ρ) by simpa using hr.mul (hz.pow 3)).congr'
    filter_upwards [good] with i hi
    dsimp [R,z]
    field_simp [show q i≠0 by linarith,show q i-1≠0 by linarith]
    <;> ring
  exact ⟨by simpa only [←sub_eq_add_neg] using scaled_power_increment _ _ _ a b,
    scaled_power_increment _ _ _ c d⟩

theorem row_scale_limits {q : ℕ→ℝ} {r : ℕ→ℕ} {ρ p : ℝ} (grow : Tendsto q atTop atTop)
    (ratio : Tendsto (fun i => (r i:ℝ)/q i) atTop (𝓝 ρ))
    (miss : Tendsto (fun i => one_miss (q i) (r i)) atTop (𝓝 p)) :
    Tendsto (fun i => (q i-1)*(same_miss (q i) (r i)-(one_miss (q i) (r i))^2)) atTop (𝓝 (p^2*(-2*ρ))) ∧
    Tendsto (fun i => (q i)^2*(cross_miss (q i) (r i)-(one_miss (q i) (r i))^2)) atTop (𝓝 (p^2*ρ)) := by
  obtain ⟨a,b⟩ := relative_scale_limits grow ratio
  constructor
  · apply ((miss.pow 2).mul a).congr'
    filter_upwards [grow.eventually_gt_atTop 1] with i hi
    change _=(q i-1)*(same_miss (q i) (r i)-_)
    rw [same_factor hi];ring
  · apply ((miss.pow 2).mul b).congr'
    filter_upwards [grow.eventually_gt_atTop 1] with i hi
    change _=(q i)^2*(cross_miss (q i) (r i)-_)
    rw [cross_factor hi];ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.relative_scale_limits
#print axioms Green51GraphDoubleCovariance.row_scale_limits
