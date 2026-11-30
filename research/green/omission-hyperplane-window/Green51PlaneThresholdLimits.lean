import Green51GlobalPlaneEnvelopes

/-! # A square-root count window for hyperplane containment -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Filter Real
open scoped Classical Topology

theorem floor_error_decay (g : ℕ → ℝ) (grow : Tendsto g atTop atTop) :
    Tendsto (fun n : ℕ => 4/(2:ℝ)^⌊g n⌋₊) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(2:ℝ)⁻¹)
    (by norm_num : (2:ℝ)⁻¹<1)).comp (tendsto_nat_floor_atTop.comp grow)
  simpa [Function.comp_def,div_eq_mul_inv,inv_pow] using h.const_mul 4

theorem error_decay : Tendsto (fun n : ℕ => 32*Real.sqrt (budget_ceiling n)) atTop (𝓝 0) := by
  simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp window_budget_decay).const_mul 32

theorem below_threshold (p g : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (room : ∀ᶠ n : ℕ in atTop, 0<g n ∧ 4*g n≤(n:ℝ)+2)
    (wide : Tendsto (fun n : ℕ => ((n:ℝ)+2)/(g n)^2) atTop (𝓝 0))
    (low : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)+g n≤(n:ℝ)+2) :
    Tendsto (fun n : ℕ => chance n (p n)) atTop (𝓝 1) := by
  have variance : Tendsto (fun n : ℕ => 2*((n:ℝ)+2)/(g n)^2) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using wide.const_mul 2
  have lower := (tendsto_const_nhds (x:=(1:ℝ))).sub variance |>.sub error_decay
  simp only [sub_zero] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1,valid,room,low,
      window_budget_decay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024))]
      with n hn v r g₀ s
    exact (global_bounds hn v.1 v.2 r.1 r.2 s.le).1 g₀
  · filter_upwards [valid] with n v
    exact (prob_unit v.1 v.2 _ _).2

theorem above_threshold (p g : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (grow : Tendsto g atTop atTop) (room : ∀ᶠ n : ℕ in atTop, 0<g n ∧ 4*g n≤(n:ℝ)+2)
    (wide : Tendsto (fun n : ℕ => ((n:ℝ)+2)/(g n)^2) atTop (𝓝 0))
    (high : ∀ᶠ n : ℕ in atTop,(n:ℝ)+2+2*g n≤hole_mean n (p n)) :
    Tendsto (fun n : ℕ => chance n (p n)) atTop (𝓝 0) := by
  have variance : Tendsto (fun n : ℕ => 2*((n:ℝ)+2)/(g n)^2) atTop (𝓝 0) := by
    simpa [mul_div_assoc] using wide.const_mul 2
  have upper := (variance.add (floor_error_decay g grow)).add error_decay
  simp only [add_zero] at upper
  apply squeeze_zero' _ _ upper
  · filter_upwards [valid] with n v
    exact (prob_unit v.1 v.2 _ _).1
  · filter_upwards [eventually_ge_atTop 1,valid,room,high,
      window_budget_decay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024))]
      with n hn v r g₀ s
    exact (global_bounds hn v.1 v.2 r.1 r.2 s.le).2 g₀

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.floor_error_decay
#print axioms Green51OmissionHyperplaneWindow.error_decay
#print axioms Green51OmissionHyperplaneWindow.below_threshold
#print axioms Green51OmissionHyperplaneWindow.above_threshold
