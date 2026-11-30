import Green51PolynomialVacancyBudgets
import Green51MesoscopicOmissionRate

/-! # Vanishing errors for growing conditioned sample sizes -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Green51GrowingOmissionLaw Filter
open scoped Topology

theorem monomial_decay (k : ℕ → ℕ) {r : ℕ} {C : ℝ} (a b : ℕ)
    (poly : ∀ᶠ n : ℕ in atTop,(k n:ℝ)≤ C*((n:ℝ)+2)^r) :
    Tendsto (fun n : ℕ => (k n:ℝ)^a*((n:ℝ)+2)^b/(2:ℝ)^n) atTop (𝓝 0) := by
  have h := (shifted_polynomial_decay (r*a+b)).const_mul (C^a)
  rw [mul_zero] at h
  apply squeeze_zero' (Filter.Eventually.of_forall (fun n => by positivity)) _ h
  filter_upwards [poly] with n cap
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg (k n) : (0:ℝ)≤ k n) cap a
  calc
    _ ≤ (C*((n:ℝ)+2)^r)^a*((n:ℝ)+2)^b/2^n := by gcongr
    _ = _ := by rw [mul_pow,pow_add,pow_mul]; ring

theorem weighted_decay (k : ℕ → ℕ) (p : ℕ → ℝ) {r : ℕ} {C : ℝ}
    (poly : ∀ᶠ n : ℕ in atTop,(k n:ℝ)≤ C*((n:ℝ)+2)^r)
    (mean : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)=k n) :
    Tendsto (fun n : ℕ => (k n:ℝ)*Real.sqrt (budget n (p n))) atTop (𝓝 0) := by
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp (monomial_decay k 6 3 poly)
  rw [Real.sqrt_zero] at h
  apply h.congr'
  filter_upwards [mean] with n eq
  dsimp only [Function.comp_def,budget]
  rw [eq]
  symm
  calc
    _ = Real.sqrt ((k n:ℝ)^2)*Real.sqrt ((k n:ℝ)^4*((n:ℝ)+2)^3/2^n) := by
      rw [Real.sqrt_sq (Nat.cast_nonneg _)]
    _ = _ := by rw [← Real.sqrt_mul (sq_nonneg _)]; congr 1; ring

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.monomial_decay
#print axioms Green51ConditionalPlaneRanks.weighted_decay
