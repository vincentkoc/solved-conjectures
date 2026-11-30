import ThetaHardyDominatedDensities
import ThetaHardyHolderLaws
import ThetaHardyDegreeFrequencies

/-! Square-integrable densities and all Lebesgue continuity sets in reduced progressions. -/
noncomputable section
open MeasureTheory Set Filter Finset ProbabilityTheory
open scoped Topology
namespace Arxiv.«2501.03234».ThetaHardyLebesguePrimeLaws
open ThetaNaturalPrimeMeans ThetaHardyPowerPrimeLaw ThetaPrimeLaw ThetaHardyDegreeFrequencies
open ThetaShortConditionalLaw ThetaDyadicLaw ThetaSignedHardyPower

theorem classes (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) {q r : ℕ}
    (hq : 0<q) (hr : r<q) (hu : r.Coprime q) :
    ∃ (ν : ProbabilityMeasure ℝ) (k : ℝ → ℝ), MemLp k 2 volume ∧
      ν.toMeasure=volume.withDensity (fun x => ENNReal.ofReal (k x)) ∧
      Tendsto (progressionLaw q r (fun p => moment p d)) atTop (𝓝 ν) ∧
      ∀ E : Set ℝ,MeasurableSet E → volume (frontier E)=0 →
        Tendsto (frequency q r d E) atTop (𝓝 (ν.toMeasure.real E)) := by
  classical
  let ν := law (markL1 hd) (positive hAP hq hr hu)
  let μ := ThetaHardyLawFourierSamples.law hd
  have dom : ν.toMeasure≤ENNReal.ofReal (q.totient:ℝ) • μ := by
    apply Measure.le_iff.mpr
    intro E me
    rw [Measure.smul_apply,smul_eq_mul]
    apply (ENNReal.toReal_le_toReal (measure_ne_top _ _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    exact ThetaHardyHolderLaws.restriction_le _ hAP hq hr hu me
  obtain ⟨g,hg,eg⟩ := ThetaHardySquareDensity.density hd
  obtain ⟨k,hk,eq⟩ := ThetaHardyDominatedDensities.dominated (Nat.cast_nonneg _) dom hg eg
  have weak := ordinary hAP hq hr hu (ThetaHardyPowerPrimeLaw.represents hd)
  refine ⟨ν,k,hk,eq,weak,?_⟩
  intro E me bd
  have ac : ν.toMeasure≪volume := eq ▸ withDensity_absolutelyContinuous _ _
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (ac bd)
  apply ((ENNReal.tendsto_toReal (measure_ne_top ν.toMeasure E)).comp H).congr'
  filter_upwards [class_nonempty hAP hq hu hr] with X hx
  change (progressionLaw q r (fun p => moment p d) X : Measure ℝ).real E=_
  rw [←integral_indicator_one me,progression_integral hx _ (measurable_one.indicator me)]
  simp only [progressionMean,indicator_apply,Pi.one_apply,Finset.sum_boole,frequency]

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    ∃ (ν : ProbabilityMeasure ℝ) (k : ℝ → ℝ), MemLp k 2 volume ∧
      ν.toMeasure=volume.withDensity (fun x => ENNReal.ofReal (k x)) ∧
      Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) := by
  obtain ⟨k,hk,eq⟩ := ThetaHardySquareDensity.density hd
  exact ⟨haarLaw (markL1 hd),k,hk,eq,ThetaHardyPowerPrimeLaw.weak hAP hd⟩

#print axioms classes
#print axioms original
end Arxiv.«2501.03234».ThetaHardyLebesguePrimeLaws
