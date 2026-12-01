import TelgarskySeparatedTails

/-! At fixed positive cubic bias the scaled Gaussian exponent at the unit-shifted endpoint
converges to four times that bias. The separation persists after a linear slope loss. -/

set_option pp.fullNames true

open Filter Topology ProbabilityTheory

namespace Arxiv.«0911.2077».UpperHalf

theorem gaussian_exponent_window {A R : ℝ} (hA : 0 < A) (hR : 4 * A < R) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ z : ℝ, z ≤ 0 → d * z ^ 2 = 8 * A / (1 - 4 * d ^ 2) →
      d * (z - 1) ^ 2 / 2 < R := by
  let f := fun d : ℝ => (Real.sqrt (8 * A / (1 - 4 * d ^ 2)) + Real.sqrt d) ^ 2 / 2
  have hf : ContinuousAt f 0 := by unfold f; fun_prop (disch := norm_num)
  have he : f 0 = 4 * A := by
    simp only [f,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,div_one,Real.sqrt_zero,add_zero,Real.sq_sqrt (show 0 ≤ 8 * A by positivity)]
    ring
  have hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := hf.continuousWithinAt
  have hsmall := hlim.eventually (gt_mem_nhds (show f 0 < R by rwa [he]))
  filter_upwards [hsmall, self_mem_nhdsWithin (a := (0 : ℝ))] with d hd hd₀ z hz hsq
  have hp : 0 < d := hd₀
  have hroot : Real.sqrt (8 * A / (1 - 4 * d ^ 2)) = Real.sqrt d * (-z) := by
    rw [← hsq, Real.sqrt_mul hp.le, Real.sqrt_sq_eq_abs, abs_of_nonpos hz]
  change (Real.sqrt (8 * A / (1 - 4 * d ^ 2)) + Real.sqrt d) ^ 2 / 2 < R at hd
  rw [hroot,show (Real.sqrt d * (-z) + Real.sqrt d) ^ 2 = (Real.sqrt d) ^ 2 * (z - 1) ^ 2 by ring,
    Real.sq_sqrt hp.le] at hd
  exact hd

theorem separated_exponent_margin {R C γ D : ℝ} (hRC : R < C) (hγ : 0 < γ) (hD : 0 < D) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Real.exp (-C / d) <
      (1 - Real.exp (-γ * d)) * (D * Real.exp (-R / d)) := by
  let c := C - R
  have hc : 0 < c := sub_pos.mpr hRC
  have hsmall : 0 < min (1 / γ) (D * γ * c ^ 2 / 4) := lt_min (by positivity) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hsmall] with d hd
  obtain ⟨hd₀,hup⟩ := hd
  have h1 := hup.trans_le (min_le_left _ _)
  have h2 := hup.trans_le (min_le_right _ _)
  have hγd : γ * d < 1 := by nlinarith only [(lt_div_iff₀ hγ).mp h1]
  have hlin : γ * d / 2 ≤ 1 - Real.exp (-γ * d) := by
    rw [neg_mul,Real.exp_neg]
    have hb := Real.add_one_le_exp (γ * d)
    have hi : (Real.exp (γ * d))⁻¹ ≤ (γ * d + 1)⁻¹ := by
      exact inv_anti₀ (by positivity) hb
    have hl : γ * d / 2 ≤ 1 - (γ * d + 1)⁻¹ := by
      have hpos : 0 < γ * d + 1 := by positivity
      apply (le_of_mul_le_mul_right _ hpos)
      field_simp
      nlinarith only [mul_nonneg (mul_nonneg hγ.le hd₀.le) (sub_nonneg.mpr hγd.le)]
    linarith
  have hquad := Real.quadratic_le_exp_of_nonneg (show 0 ≤ c / d by positivity)
  have hb : (c / d) ^ 2 / 2 ≤ Real.exp (c / d) := by linarith [show 0 ≤ c / d by positivity]
  have hq : Real.exp (-(c / d)) ≤ 2 * d ^ 2 / c ^ 2 := by
    rw [Real.exp_neg]
    have h := inv_anti₀ (show 0 < (c / d) ^ 2 / 2 by positivity) hb
    simpa only [inv_div,div_pow,div_div_eq_mul_div,mul_comm] using h
  have hs : 2 * d ^ 2 / c ^ 2 < D * (γ * d / 2) := by
    apply (div_lt_iff₀ (sq_pos_of_pos hc)).mpr
    nlinarith only [mul_lt_mul_of_pos_right h2 hd₀]
  have hh := (hq.trans_lt hs).trans_le (mul_le_mul_of_nonneg_left hlin hD.le)
  rw [show -C / d = -(c / d) + -R / d by dsimp [c]; ring,Real.exp_add]
  nlinarith only [mul_lt_mul_of_pos_right hh (Real.exp_pos (-R / d))]

#print axioms Arxiv.«0911.2077».UpperHalf.gaussian_exponent_window
#print axioms Arxiv.«0911.2077».UpperHalf.separated_exponent_margin

end Arxiv.«0911.2077».UpperHalf
