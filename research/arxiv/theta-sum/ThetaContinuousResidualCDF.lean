import Mathlib.Probability.CDF

/-! An atomless probability measure with full real support has a continuous, strictly increasing CDF. -/
namespace Arxiv.«2501.03234».ThetaContinuousResidualCDF
open Filter Topology Set MeasureTheory ProbabilityTheory
noncomputable section

theorem original (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (support : ∀ y : ℝ,∀ d : ℝ,0 < d → 0 < μ (Metric.ball y d)) :
    Continuous (cdf μ) ∧ StrictMono (cdf μ) := by
  let F := cdf μ
  constructor
  · apply continuous_iff_continuousAt.mpr;intro x
    apply F.mono.continuousAt_iff_leftLim_eq_rightLim.mpr
    rw [F.rightLim_eq]
    have h := F.measure_singleton x
    rw [show F.measure=μ from measure_cdf _,measure_singleton] at h
    exact le_antisymm (F.mono.leftLim_le le_rfl) (sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp h.symm))
  · intro a b hab
    have pos := support ((a+b)/2) ((b-a)/2) (by linarith)
    have s : Metric.ball ((a+b)/2) ((b-a)/2) ⊆ Ioc a b := by
      rw [Real.ball_eq_Ioo];intro x ⟨h₁,h₂⟩;constructor <;> linarith
    have p := pos.trans_le (measure_mono s)
    rw [←measure_cdf μ,(cdf μ).measure_Ioc] at p
    exact sub_pos.mp (ENNReal.ofReal_pos.mp p)

#print axioms original
end
end Arxiv.«2501.03234».ThetaContinuousResidualCDF
