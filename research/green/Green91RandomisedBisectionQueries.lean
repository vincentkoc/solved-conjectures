import Green91ExpectedQueryBudget

/-! # Adaptive trees with an independent random seed and a mean query budget -/

open MeasureTheory Finset Filter Real Green91AdaptiveQueryLowerBound Green91BisectionQueryRates
open Green91ExpectedQueryBudget Green91QueryTailConstants
open scoped ENNReal Topology

namespace Green91RandomisedBisectionQueries

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Average the graph success probability with respect to the independent seed law. -/
noncomputable def mixedSuccess {n : ℕ} (μ : Measure Ω) (T : Ω → Algorithm n) (b : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, Green91.prob n (succeeds (T ω) b) ∂μ

/-- The mean distinct-query count over both the graph and the independent seed. -/
noncomputable def mixedQueries {n : ℕ} (μ : Measure Ω) (T : Ω → Algorithm n) : ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (expectedQueries (T ω)) ∂μ

theorem mixed_bound (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 2 ≤ n)
    (T : Ω → Algorithm n) {η : ℝ} (hp : 0 < η) :
    mixedSuccess μ T ((1/2+η)*n) ≤ ENNReal.ofReal (error η n) +
      (ENNReal.ofReal ((scale η)^2))⁻¹ * (mixedQueries μ T / (n:ℝ≥0∞)^2) := by
  let a := ((scale η)^2)⁻¹
  let d := ((n:ℝ)^2)⁻¹
  have ah : 0 ≤ a := by dsimp [a];positivity
  have dh : 0 ≤ d := by dsimp [d];positivity
  have ep : 0 ≤ error η n := by unfold error;positivity
  have point (ω : Ω) : Green91.prob n (succeeds (T ω) ((1/2+η)*n)) ≤
      ENNReal.ofReal (error η n)+ ENNReal.ofReal (a*d)*ENNReal.ofReal (expectedQueries (T ω)) := by
    have h := ENNReal.ofReal_le_ofReal (expected_failure hn (T ω) hp)
    rw [ENNReal.ofReal_toReal (by unfold Green91.prob;finiteness)] at h
    apply h.trans_eq
    rw [ENNReal.ofReal_add ep (div_nonneg (expected_nonneg _) (by positivity)),
      ←ENNReal.ofReal_mul (mul_nonneg ah dh)]
    congr 2
    simp only [a,d,div_eq_mul_inv,mul_inv_rev]
    ring
  unfold mixedSuccess
  apply (lintegral_mono point).trans_eq
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul ah]
  change _ + ENNReal.ofReal a * ENNReal.ofReal d * mixedQueries μ T = _
  have dn : ENNReal.ofReal d = ((n:ℝ≥0∞)^2)⁻¹ := by
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    simp [d,ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hn')]
  have an : ENNReal.ofReal a = (ENNReal.ofReal ((scale η)^2))⁻¹ := by
    exact ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (scale_pos hp))
  rw [dn,an,div_eq_mul_inv]
  ac_rfl

theorem expected_subquadratic {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (T : ∀ n, Ω n → Algorithm n)
    (work : Tendsto (fun n => mixedQueries (μ n) (T n)/(n:ℝ≥0∞)^2) atTop (𝓝 0))
    {η : ℝ} (hp : 0<η) :
    Tendsto (fun n => mixedSuccess (μ n) (T n) ((1/2+η)*n)) atTop (𝓝 0) := by
  have er := ENNReal.tendsto_ofReal (error_tends_to_zero hp)
  have ac : (ENNReal.ofReal ((scale η)^2))⁻¹ ≠ ∞ := by
    simp [ENNReal.ofReal_eq_zero,not_le_of_gt (sq_pos_of_pos (scale_pos hp))]
  have cw := (ENNReal.continuous_const_mul ac).continuousAt.tendsto.comp work
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℕ => 0) tendsto_const_nhds
    (h := fun n => ENNReal.ofReal (error η n)+(ENNReal.ofReal ((scale η)^2))⁻¹*
      (mixedQueries (μ n) (T n)/(n:ℝ≥0∞)^2)) ?_ (Eventually.of_forall fun _ => bot_le) ?_
  · simpa only [ENNReal.ofReal_zero,mul_zero,zero_add,Function.comp_def] using er.add cw
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact mixed_bound (μ n) hn (T n) hp

#print axioms mixed_bound
#print axioms expected_subquadratic
end Green91RandomisedBisectionQueries
