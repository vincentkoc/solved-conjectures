import Green35ConvolutionFourierGap

/-! A phase-aligned exponential test for any real probability law. -/

namespace Green35RenyiDualEstimate

open Real MeasureTheory Green35SemicircleFourierWitness

theorem aligned (μ : Measure ℝ) [IsProbabilityMeasure μ] (t : ℝ) :
    ∃ phase : ℝ, (∫ x, Real.cos (t*x+phase) ∂μ) = ‖charFun μ t‖ := by
  let z := charFun μ t
  let phase := -Complex.arg z
  let w := Complex.exp ((phase:ℂ)*Complex.I)
  have rot : z*w = (‖z‖:ℂ) := by
    calc
      z*w = ((‖z‖:ℂ)*Complex.exp ((Complex.arg z:ℂ)*Complex.I))*w :=
        congrArg (· * w) (Complex.norm_mul_exp_arg_mul_I z).symm
      _ = _ := by
        dsimp [w,phase]
        rw [mul_assoc, ← Complex.exp_add]
        simp
  let χ := fun x : ℝ => Complex.exp (((t*x:ℝ):ℂ)*Complex.I)
  have hχ : Integrable χ μ := character_integrable μ t
  have hrot : (∫ x, χ x*w ∂μ) = (‖z‖:ℂ) := by
    rw [integral_mul_const]
    change (∫ x, Complex.exp (((t*x:ℝ):ℂ)*Complex.I) ∂μ)*w = _
    simpa only [z, charFun_apply_real, Complex.ofReal_mul] using rot
  refine ⟨phase,?_⟩
  have hre := integral_re (hχ.mul_const w)
  calc
    _ = ∫ x, (χ x*w).re ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      dsimp [χ,w]
      rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
    _ = _ := by
      change (∫ x, RCLike.re (χ x*w) ∂μ) = _
      rw [hre, hrot]
      rfl

theorem exp_test (μ : Measure ℝ) [IsProbabilityMeasure μ] (t s : ℝ) :
    ∃ phase : ℝ, Real.exp (s * ‖charFun μ t‖) ≤
      ∫ x, Real.exp (s*Real.cos (t*x+phase)) ∂μ := by
  obtain ⟨phase,hp⟩ := aligned μ t
  refine ⟨phase,?_⟩
  let F := fun x : ℝ => s * Real.cos (t*x+phase)
  have hb (x : ℝ) : |F x| ≤ |s| := by
    dsimp [F]
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg s)
  have hi : Integrable F μ := (integrable_const |s|).mono' (by dsimp [F]; fun_prop)
    (Filter.Eventually.of_forall fun x => hb x)
  have he : Integrable (Real.exp ∘ F) μ := (integrable_const (Real.exp |s|)).mono'
    (by dsimp [F]; fun_prop) (Filter.Eventually.of_forall fun x => by
      rw [Function.comp_apply, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hb x)))
  have hj := convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hi he
  have hmean : (∫ x, F x ∂μ) = s * ‖charFun μ t‖ := by
    dsimp [F]
    rw [integral_const_mul, hp]
  rwa [hmean] at hj

end Green35RenyiDualEstimate
