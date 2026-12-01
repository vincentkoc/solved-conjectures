import Green35SemicircleDualPolynomial

/-! A separating inequality for the first, second and fourth cosine moments. -/

namespace Green35SemicircleHarmonicBound

open MeasureTheory Green35SemicircleDualPolynomial

noncomputable def cosMean (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ x, Real.cos ((k:ℝ)*x) ∂μ

theorem cos_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℝ) :
    Integrable (fun x : ℝ => Real.cos (k*x)) μ :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall
    (fun x => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (k*x)))

theorem separating (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ θ ∂μ, 0 ≤ Real.cos θ) :
    6 ≤ 6 * Real.sqrt 3 * cosMean μ 1 - 5 * cosMean μ 2 + cosMean μ 4 := by
  have h₁ : Integrable (fun x : ℝ => 6*Real.sqrt 3*Real.cos x) μ := by
    simpa using (cos_integrable μ 1).const_mul (6*Real.sqrt 3)
  have h₂ := (cos_integrable μ 2).const_mul 5
  have h₄ := cos_integrable μ 4
  have integralBound := integral_mono_ae (integrable_const (6:ℝ)) ((h₁.sub h₂).add h₄)
    (hs.mono (fun θ ht => dual ht))
  rw [integral_add' (h₁.sub h₂) h₄, integral_sub' h₁ h₂] at integralBound
  simpa [cosMean, Measure.real, integral_const_mul] using integralBound

theorem mode (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ θ ∂μ, 0 ≤ Real.cos θ) :
    bias ≤ cosMean μ 1 ∨ bias ≤ -cosMean μ 2 ∨ bias ≤ cosMean μ 4 := by
  by_contra! small
  obtain ⟨a,b,c⟩ := small
  have h := separating μ hs
  have hp : 0 < 6*Real.sqrt 3 := by positivity
  have h₁ := mul_lt_mul_of_pos_left a hp
  linarith only [h, h₁, b, c, scale]

end Green35SemicircleHarmonicBound
