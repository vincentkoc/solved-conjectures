import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Function.L2Space

/-! # Variance estimates for sums of finite event indicators -/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
namespace Arxiv.«2406.10319».RankCollisions

variable {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] [Fintype I]

noncomputable def eventCount (E : I → Set Ω) (x : Ω) : ℝ :=
  ∑ i, (E i).indicator (fun _ => (1:ℝ)) x

theorem finite_memLp (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) : MemLp f 2 μ :=
  (memLp_two_iff_integrable_sq (measurable_of_finite f).aestronglyMeasurable).mpr Integrable.of_finite

theorem event_mean (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω) :
    ∫ x, eventCount E x ∂μ = ∑ i, μ.real (E i) := by
  unfold eventCount
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator_const (1:ℝ) (E i).toFinite.measurableSet,smul_eq_mul,mul_one]

theorem event_variance (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (h : ∀ i j, i ≠ j → μ.real (E i ∩ E j) ≤ μ.real (E i)*μ.real (E j)) :
    variance (eventCount E) μ ≤ ∑ i, μ.real (E i) := by
  classical
  let X (i : I) := (E i).indicator (fun _ => (1:ℝ))
  have pair (i j : I) : covariance (X i) (X j) μ =
      μ.real (E i ∩ E j)-μ.real (E i)*μ.real (E j) := by
    have prod : X i * X j = (E i ∩ E j).indicator (fun _ => (1:ℝ)) := by
      funext x
      by_cases hi : x ∈ E i <;> by_cases hj : x ∈ E j <;> simp [X,Set.indicator,hi,hj]
    rw [covariance_eq_sub (finite_memLp _ _) (finite_memLp _ _),prod]
    simp only [X,integral_indicator_const (1:ℝ) (E i ∩ E j).toFinite.measurableSet,
      integral_indicator_const (1:ℝ) (E i).toFinite.measurableSet,
      integral_indicator_const (1:ℝ) (E j).toFinite.measurableSet,smul_eq_mul,mul_one]
  rw [← covariance_self (measurable_of_finite _).aemeasurable]
  change covariance (fun x => ∑ i, X i x) (fun x => ∑ j, X j x) μ ≤ _
  rw [covariance_fun_sum_fun_sum (fun _ => finite_memLp _ _) (fun _ => finite_memLp _ _)]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, (if j=i then μ.real (E i) else 0) := by
      apply sum_le_sum
      intro j _
      rw [pair]
      by_cases eq : j=i
      · subst j; simp; positivity
      · rw [if_neg eq]; linarith only [h i j (Ne.symm eq)]
    _ = _ := by simp

theorem event_deviation (μ : Measure Ω) [IsProbabilityMeasure μ] (E : I → Set Ω)
    (h : ∀ i j, i ≠ j → μ.real (E i ∩ E j) ≤ μ.real (E i)*μ.real (E j)) {z : ℝ} (hz : 0 < z) :
    μ {x | z ≤ |eventCount E x - ∑ i, μ.real (E i)|} ≤ ENNReal.ofReal ((∑ i, μ.real (E i))/z^2) := by
  rw [← event_mean μ E]
  apply (meas_ge_le_variance_div_sq (finite_memLp μ _) hz).trans
  rw [event_mean μ E]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (event_variance μ E h) (sq_nonneg _))

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.finite_memLp
#print axioms Arxiv.«2406.10319».RankCollisions.event_mean
#print axioms Arxiv.«2406.10319».RankCollisions.event_variance
#print axioms Arxiv.«2406.10319».RankCollisions.event_deviation
