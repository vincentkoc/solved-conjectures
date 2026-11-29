import ThetaHardyLaurentCoefficient
import ThetaHardyExceptionalProfiles
import ThetaHardyEndpointIdentification

/-! The boundary after odd-zeta subtraction has the law of the original centered prime theta residual. -/
noncomputable section
open Filter Topology Set Complex MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPrimeBoundaryLaw
open ThetaProfiniteUnits ThetaHardyProfileContinuation ThetaHardyProfilePole ThetaHardyEndpointDenominators
open ThetaHardyDiagonalContinuation ThetaHardyEndpointIdentification ThetaPrimeLaw ThetaDiagonalConstant
open ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans ThetaHardyLaurentCoefficient

def statistic (p : ℕ) : ℝ := (S p:ℝ)/p-Real.log p/2-diagonalConstant

theorem continuation : ∀ᵐ x ∂haar,
    EqOn (extended x) (ThetaHardyDirichletProfile.profile x) right ∧
    MeromorphicOn (extended x) {s : ℂ | 32/33 < s.re} ∧
    AnalyticOnNhd ℂ (extended x) ({s : ℂ | 32/33 < s.re} \ {1}) ∧
    meromorphicOrderAt (extended x) 1=(-1:ℤ) ∧
    Tendsto (fun s : ℂ => (s-1)*extended x s) (𝓝[≠] 1) (𝓝 (1/2)) ∧
    Tendsto (fun s : ℂ => extended x s-1/(2*(s-1))) (𝓝[≠] 1) (𝓝 ((endpoint x+shift:ℝ):ℂ)) ∧
    Tendsto (fun s : ℂ => ThetaHardyDirichletProfile.profile x s-diagonal s)
      (𝓝[right] 1) (𝓝 (endpoint x:ℂ)) := by
  have h : region={s : ℂ | 32/33 < s.re} := by
    ext s;norm_num [region,ThetaHardyEndpointPowerSaving.saving]
  filter_upwards [agrees] with x hx
  rw [← h]
  exact ⟨hx.2,meromorphic hx.1,analytic_off hx.1,order_one hx.1,residue_half hx.1,coefficient hx.1,boundary hx.1 hx.2⟩

theorem original (hAP : ProgressionMangoldt) :
    Tendsto (empirical statistic) atTop (𝓝 (haarLaw (asL1 endpoint))) := by
  exact empirical_tendsto hAP ThetaHardyEndpointIdentification.represents

def translation : ℝ → ℝ := fun t => t+shift
lemma translation_cont : Continuous translation := continuous_id.add continuous_const

theorem laurent_law (hAP : ProgressionMangoldt) :
    Tendsto (empirical (fun p => statistic p+shift)) atTop
      (𝓝 ((haarLaw (asL1 endpoint)).map translation_cont.measurable.aemeasurable)) := by
  have h := (ProbabilityMeasure.continuous_map translation_cont).continuousAt.tendsto.comp (original hAP)
  apply h.congr'
  filter_upwards with X
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply,empirical,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map translation_cont.measurable (measurable_of_countable _)]
  rfl

#print axioms laurent_law
#print axioms continuation
#print axioms original
end Arxiv.«2501.03234».ThetaHardyPrimeBoundaryLaw
