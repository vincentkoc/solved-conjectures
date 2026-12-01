import Green35SemicircleHarmonicBound

/-! Complex Fourier coefficients of an arbitrary probability law on a semicircle. -/

namespace Green35SemicircleFourierWitness

open MeasureTheory Green35SemicircleHarmonicBound Green35SemicircleDualPolynomial

theorem character_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun x : ℝ => Complex.exp (((t*x:ℝ):ℂ)*Complex.I)) μ :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x =>
    (Complex.norm_exp_ofReal_mul_I (t*x)).le)

theorem real_coefficient (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    (charFun μ (k:ℝ)).re = cosMean μ k := by
  rw [charFun_apply_real, cosMean]
  have h := integral_re (character_integrable μ (k:ℝ))
  simp only [← Complex.ofReal_mul]
  simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] using h.symm

theorem witness (μ : Measure ℝ) [IsProbabilityMeasure μ] (hs : ∀ᵐ θ ∂μ, 0 ≤ Real.cos θ) :
    ∃ k ∈ ({1,2,4} : Finset ℕ), bias ≤ ‖charFun μ (k:ℝ)‖ := by
  have cap (k : ℕ) : |cosMean μ k| ≤ ‖charFun μ (k:ℝ)‖ := by
    rw [← real_coefficient]
    exact Complex.abs_re_le_norm _
  rcases mode μ hs with h | h | h
  · exact ⟨1, by decide, h.trans ((le_abs_self _).trans (cap 1))⟩
  · exact ⟨2, by decide, h.trans ((neg_le_abs _).trans (cap 2))⟩
  · exact ⟨4, by decide, h.trans ((le_abs_self _).trans (cap 4))⟩

theorem interval_witness (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1) :
    ∃ k ∈ ({1,2,4} : Finset ℕ), bias ≤ ‖charFun μ (Real.pi*(k:ℝ))‖ := by
  let ν := μ.map (· + (-(1/2):ℝ))
  let ρ := ν.map (Real.pi * ·)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map (by fun_prop)
  have cent : ∀ᵐ y ∂ν, -(1/2:ℝ) ≤ y ∧ y ≤ 1/2 := by
    change ∀ᵐ y ∂μ.map _, _
    apply (ae_map_iff (by fun_prop) (by measurability)).mpr
    filter_upwards [hs] with x hx
    obtain ⟨h₁,h₂⟩ := hx
    constructor <;> linarith
  have hr : ∀ᵐ θ ∂ρ, 0 ≤ Real.cos θ := by
    change ∀ᵐ θ ∂ν.map _, _
    apply (ae_map_iff (by fun_prop) (by measurability)).mpr
    filter_upwards [cent] with y hy
    apply Real.cos_nonneg_of_mem_Icc
    constructor <;> nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hy.1 Real.pi_pos.le,
      mul_le_mul_of_nonneg_left hy.2 Real.pi_pos.le]
  obtain ⟨k,hk,hval⟩ := witness ρ hr
  refine ⟨k,hk,?_⟩
  dsimp [ρ,ν] at hval
  simpa only [charFun_map_mul, charFun_map_add_const, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one] using hval

end Green35SemicircleFourierWitness
