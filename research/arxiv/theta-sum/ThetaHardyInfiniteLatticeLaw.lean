import ThetaHardyLatticeDecoder
import ThetaOddRowLatticePrediction
import ThetaContinuousPrimeObservables
import Mathlib.Topology.Metrizable.Uniformity

/-! The full countable array of actual prime moments converges jointly with the residual to the graph of the decoder. -/
noncomputable section
open Finset Filter Topology MeasureTheory Set
open scoped Uniformity
namespace Arxiv.«2501.03234».ThetaHardyInfiniteLatticeLaw
open ThetaHardyLatticeDecoder ThetaHardyBinomialWeights ThetaSignedHardyPower ThetaHardyPowerFunction
open ThetaContinuousPrimeObservables ThetaProfiniteUnits ThetaPrimeUnitLifts ThetaCharacterPrimeMeans
open ThetaNaturalPrimeMeans ThetaPrimeLaw

abbrev Series := ℕ → ℝ
local instance : MetricSpace Series := UniformSpace.metricSpace Series

def actual (d : ℝ) (p j : ℕ) := moment p (degree d j)

theorem close {d : ℝ} (hd : 0<d) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → dist (actual d p) (readings d (point p))<ε := by
  let L := ThetaPrimeAmplitudeLimit.primes
  have U : Tendsto (fun p : ℕ => (actual d p,readings d (point p))) L (𝓤 Series) := by
    rw [Pi.uniformity]
    apply tendsto_iInf.mpr
    intro j
    rw [tendsto_comap_iff,tendsto_uniformity_iff_dist_tendsto_zero]
    apply Metric.tendsto_nhds.mpr
    intro η hη
    change ∀ᶠ p : ℕ in ThetaPrimeAmplitudeLimit.primes,dist (dist _ _) 0<η
    rw [ThetaPrimeAmplitudeLimit.primes,eventually_inf_principal]
    simpa only [Function.comp_apply,actual,readings,Real.dist_eq,sub_zero,abs_abs,Set.mem_ofPred_eq] using
      approximates (degree_pos hd j) hη
  have D := Metric.tendsto_nhds.mp (tendsto_uniformity_iff_dist_tendsto_zero.mp U) ε he
  change ∀ᶠ p : ℕ in ThetaPrimeAmplitudeLimit.primes,dist (dist _ _) 0<ε at D
  rw [ThetaPrimeAmplitudeLimit.primes,eventually_inf_principal] at D
  simpa only [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,Set.mem_ofPred_eq] using D

theorem joint (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    ∃ ν : ProbabilityMeasure (Series×ℝ),
      Tendsto (ThetaLiftedPrimeMeasures.empirical (fun p => (actual d p,residual p))) atTop (𝓝 ν) ∧
      (∀ᵐ z ∂(ν : Measure (Series×ℝ)),z.2=decode d z.1) ∧
      (ν : Measure (Series×ℝ)).support=range (readings d) ×ˢ univ := by
  obtain ⟨F,hF,hx⟩ := ThetaHardyLatticeDecoder.represents hd
  let g := readings d
  have hg := continuous_readings hd
  refine ⟨ThetaContinuousPrimeObservables.law hg F,
    ThetaContinuousPrimeObservables.limit hAP hF hg (close hd),?_,
    ThetaContinuousPrimeObservables.support hAP hF hg⟩
  have B : MeasurableSet {z : Series×ℝ | z.2=decode d z.1} :=
    measurableSet_eq_fun measurable_snd ((measurable_decoder d).comp measurable_fst)
  have J : Measurable (fun x : G => (x,F x)) := measurable_id.prodMk (Lp.stronglyMeasurable F).measurable
  change ∀ᵐ z ∂(Measure.map (ThetaContinuousPrimeObservables.image g) (Measure.map (fun x : G => (x,F x)) haar)),z.2=decode d z.1
  rw [Measure.map_map (continuous_image hg).measurable J]
  exact (ae_map_iff ((continuous_image hg).measurable.comp J).aemeasurable B).mpr hx

theorem odd (hAP : ProgressionMangoldt) :
    ∃ ν : ProbabilityMeasure (Series×ℝ),
      Tendsto (ThetaLiftedPrimeMeasures.empirical (fun p => (fun j => ThetaOddRowLatticePrediction.oddMoment j p,residual p)))
        atTop (𝓝 ν) ∧ (∀ᵐ z ∂(ν : Measure (Series×ℝ)),z.2=decode 2 z.1) ∧
      (ν : Measure (Series×ℝ)).support=range (readings 2) ×ˢ univ := by
  have eq : actual 2=(fun p j => ThetaOddRowLatticePrediction.oddMoment j p) := funext (fun p => funext (ThetaOddRowLatticePrediction.raw_eq p))
  simpa only [eq] using joint hAP (d:=2) (by norm_num)

#print axioms close
#print axioms joint
#print axioms odd
end Arxiv.«2501.03234».ThetaHardyInfiniteLatticeLaw
