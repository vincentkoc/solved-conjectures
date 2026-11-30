import Green51CovarianceScaleLimits

/-! # Limit of the exact variance at a fixed rectangular aspect ratio -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51GraphDoubleCovariance

theorem covariance_limit {s q : ℕ→ℝ} {r : ℕ→ℕ} {β ρ p : ℝ}
    (gs : Tendsto s atTop atTop) (gq : Tendsto q atTop atTop)
    (aspect : Tendsto (fun i => q i/s i) atTop (𝓝 β))
    (mass : Tendsto (fun i => (r i:ℝ)/q i) atTop (𝓝 ρ))
    (one : Tendsto (fun i => one_miss (q i) (r i)) atTop (𝓝 p)) :
    Tendsto (fun i => normalized_variance (s i) (q i) (one_miss (q i) (r i))
      (same_miss (q i) (r i)) (cross_miss (q i) (r i))) atTop
      (𝓝 (β*(p*(1-p)+p^2*(-2*ρ))+p^2*ρ)) := by
  have si : Tendsto (fun i => (s i)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp gs
  have h1 := ((tendsto_const_nhds (x:=(1:ℝ))).sub si).mul aspect
  have h2 := ((tendsto_const_nhds (x:=(1:ℝ))).sub si).mul
    ((tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_const_nhds (x:=(2:ℝ))).mul si))
  have wt : Tendsto (fun i => (s i-1)*q i/(s i)^2) atTop (𝓝 β) := by
    apply (show Tendsto (fun i => (1-(s i)⁻¹)*(q i/s i)) atTop (𝓝 β) by simpa using h1).congr'
    filter_upwards [gs.eventually_gt_atTop 0] with i hi
    field_simp [hi.ne'] <;> ring
  have ww : Tendsto (fun i => (s i-1)*(s i-2)/(s i)^2) atTop (𝓝 1) := by
    apply (show Tendsto (fun i => (1-(s i)⁻¹)*(1-2*(s i)⁻¹)) atTop (𝓝 1) by simpa using h2).congr'
    filter_upwards [gs.eventually_gt_atTop 0] with i hi
    field_simp [hi.ne'] <;> ring
  obtain ⟨a,b⟩ := row_scale_limits gq mass one
  simpa only [one_mul,normalized_variance] using
    (wt.mul ((one.mul ((tendsto_const_nhds (x:=(1:ℝ))).sub one)).add a)).add (ww.mul b)

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.covariance_limit
