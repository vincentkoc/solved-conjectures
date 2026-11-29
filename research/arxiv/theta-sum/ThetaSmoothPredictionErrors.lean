import ThetaPrimeResidualGraphExclusion
import ThetaContinuousErrorSupport
import ThetaContinuousPredictorModels
import ThetaHardyDegreeFrequencies

/-! All fixed-class laws for the difference between the original residual and a continuous prime predictor. -/
noncomputable section
open Filter Topology Set MeasureTheory ProbabilityTheory Finset
namespace Arxiv.«2501.03234».ThetaSmoothPredictionErrors
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaShortConditionalLaw ThetaDyadicLaw ThetaPrimeDensity ThetaContinuousPredictorModels

def frequency (q r : ℕ) (f : ℕ → ℝ) (E : Set ℝ) (X : ℕ) : ℝ := by
  classical
  let s := primeSet (fun n => n%q=r) X
  exact (s.filter (fun p => f p∈E)).card/(s.card:ℝ)

def classLaw (q r : ℕ) (f : ℕ → ℝ) (ν : ProbabilityMeasure ℝ) :=
  Tendsto (progressionLaw q r f) atTop (𝓝 ν) ∧ NullSingletonClass (ν : Measure ℝ) ∧
  Continuous (cdf (ν : Measure ℝ)) ∧ StrictMono (cdf (ν : Measure ℝ)) ∧
  (∀ E : Set ℝ,MeasurableSet E → (frontier E).Countable →
    Tendsto (frequency q r f E) atTop (𝓝 ((ν : Measure ℝ).real E)))

theorem ordinary (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {f : ℕ → ℝ} {g : G → ℝ} (hg : Continuous g) (hc : close f g) (hs : ThetaSmoothPrimePredictors.negligible g) :
    ∃ ν : ProbabilityMeasure ℝ,classLaw q r (fun p => residual p-f p) ν := by
  classical
  obtain ⟨F,hF⟩ := exists_haar_representative hAP ThetaPrimeLaw.residual_approximable
  obtain ⟨H,rep,hH⟩ := difference hF hg hc
  have ac : NullSingletonClass (haarLaw H : Measure ℝ) := by
    change NullSingletonClass (Measure.map (fun x : G => H x) haar)
    rw [Measure.map_congr hH]
    exact ThetaPrimeResidualGraphExclusion.law hAP hF hg.measurable hs
  let _ : NullSingletonClass (haarLaw H : Measure ℝ) := ac
  let ν := law H (positive hAP hq hr hu)
  let _ : NullSingletonClass (ν : Measure ℝ) := ThetaAtomlessClassLaws.restricted H _
  have C := ThetaContinuousResidualCDF.original (ν : Measure ℝ) (fun y _ hd =>
    ThetaContinuousErrorSupport.original hAP hF hg hH _ Metric.isOpen_ball ⟨y,Metric.mem_ball_self hd⟩)
  have weak := ThetaHardyDegreeFrequencies.ordinary hAP hq hr hu rep
  refine ⟨ν,weak,inferInstance,C.1,C.2,?_⟩
  intro E me bd
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (bd.measure_zero (ν : Measure ℝ))
  apply ((ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) E)).comp lim).congr'
  filter_upwards [class_nonempty hAP hq hu hr] with X hx
  change (progressionLaw q r (fun p => residual p-f p) X : Measure ℝ).real E=_
  rw [←integral_indicator_one me,progression_integral hx _ (measurable_one.indicator me)]
  simp only [progressionMean,indicator_apply,Pi.one_apply,Finset.sum_boole,frequency]

#print axioms ordinary
end Arxiv.«2501.03234».ThetaSmoothPredictionErrors
