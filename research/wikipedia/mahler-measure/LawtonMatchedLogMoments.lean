import LawtonCenteredLogEstimate
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Equal centered moments control the difference between two logarithmic integrals. -/

open MeasureTheory Finset

namespace MultivariableMahlerMeasure.Quantitative

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

private theorem compact_integrable {μ : Measure Ω} [IsFiniteMeasure μ] {Y : Ω → ℝ}
    {a b : ℝ} (hY : Measurable Y) (bounds : ∀ᵐ x ∂μ, Y x ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : Measurable g) (hc : ContinuousOn g (Set.Icc a b)) :
    Integrable (fun x => g (Y x)) μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact Integrable.of_bound (hg.comp hY).aestronglyMeasurable C
    (bounds.mono fun x hx => hC (Y x) hx)

private theorem log_mean_error {μ : Measure Ω} [IsProbabilityMeasure μ] (k : ℕ)
    {a b : ℝ} (ha : 0<a) {Y : Ω → ℝ} (hY : Measurable Y)
    (bounds : ∀ᵐ x ∂μ, Y x ∈ Set.Icc a b) :
    |(∫ x, Real.log (Y x) ∂μ) - (Real.log ((a+b)/2) -
      ∑ j ∈ range k, (∫ x, (1-Y x/((a+b)/2))^(j+1) ∂μ)/(j+1))| ≤
        ((b-a)/(b+a))^(k+1)/(1-(b-a)/(b+a)) := by
  let c := (a+b)/2
  have hlog := compact_integrable hY bounds Real.measurable_log
    (Real.continuousOn_log.mono fun y hy => ne_of_gt (ha.trans_le hy.1))
  have hterm (j : ℕ) : Integrable (fun x => (1-Y x/c)^(j+1)/(j+1)) μ :=
    compact_integrable hY bounds (g := fun y => (1-y/c)^(j+1)/(j+1)) (by fun_prop)
      (by fun_prop)
  have happrox : Integrable (fun x => logApprox k c (Y x)) μ := by
    exact (integrable_const _).sub (integrable_finsetSum _ fun j _ => hterm j)
  have eq : ∫ x, logApprox k c (Y x) ∂μ = Real.log c -
      ∑ j ∈ range k, (∫ x, (1-Y x/c)^(j+1) ∂μ)/(j+1) := by
    unfold logApprox
    rw [integral_sub (integrable_const _) (integrable_finsetSum _ fun j _ => hterm j),
      integral_finsetSum _ fun j _ => hterm j]
    simp [integral_div]
  change |(∫ x, Real.log (Y x) ∂μ) - _| ≤ _
  rw [← eq, ← integral_sub hlog happrox]
  have he := norm_integral_le_of_norm_le_const
    (f := fun x => Real.log (Y x) - logApprox k c (Y x))
    (C := ((b-a)/(b+a))^(k+1)/(1-(b-a)/(b+a)))
    (bounds.mono fun x hx => centered_log_error k ha hx.1 hx.2)
  simpa [Real.norm_eq_abs] using he

theorem matched_moment_log_gap {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Y : Ω → ℝ} {Z : Ω' → ℝ}
    {a b : ℝ} (ha : 0<a) (k : ℕ) (hY : Measurable Y) (hZ : Measurable Z)
    (bY : ∀ᵐ x ∂μ, Y x ∈ Set.Icc a b) (bZ : ∀ᵐ x ∂ν, Z x ∈ Set.Icc a b)
    (moments : ∀ j < k, (∫ x, (1-Y x/((a+b)/2))^(j+1) ∂μ) =
      ∫ x, (1-Z x/((a+b)/2))^(j+1) ∂ν) :
    |(∫ x, Real.log (Y x) ∂μ) - (∫ x, Real.log (Z x) ∂ν)| ≤
      2*(((b-a)/(b+a))^(k+1)/(1-(b-a)/(b+a))) := by
  have h₁ := log_mean_error k ha hY bY
  have h₂ := log_mean_error k ha hZ bZ
  have eq := Finset.sum_congr (s₁ := range k) rfl (fun j hj =>
    congrArg (fun t : ℝ => t/(j+1)) (moments j (mem_range.mp hj)))
  rw [eq] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

#print axioms MultivariableMahlerMeasure.Quantitative.matched_moment_log_gap

end MultivariableMahlerMeasure.Quantitative
