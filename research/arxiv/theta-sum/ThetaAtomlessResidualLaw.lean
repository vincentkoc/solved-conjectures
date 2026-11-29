import ThetaAtomlessHaarResidual
import ThetaPrimeResidualLaw

/-! The limiting law for the original signed theta residual has no atoms. Every Borel
set with countable boundary has its limiting prime frequency, including every interval. -/
namespace Arxiv.«2501.03234».ThetaAtomlessResidualLaw
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeDensity
noncomputable section

def frequency (E : Set ℝ) (X : ℕ) : ℝ := (primeSet (fun p => (S p:ℝ)/p-Real.log p/2 ∈ E) X).card/(X.primeCounting:ℝ)

theorem sets {ν : ProbabilityMeasure ℝ} [NullSingletonClass (ν : Measure ℝ)]
    (weak : Tendsto (empirical (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν))
    {E : Set ℝ} (me : MeasurableSet E) (bd : (frontier E).Countable) :
    Tendsto (frequency E) atTop (𝓝 ((ν : Measure ℝ).real E)) := by
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' weak (bd.measure_zero (ν : Measure ℝ))
  have V := (ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) E)).comp H
  apply V.congr'
  filter_upwards [eventually_ge_atTop 2] with X h
  exact empirical_real_set h _ me

theorem original (hAP : ProgressionMangoldt) :
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (empirical (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν) ∧
      NullSingletonClass (ν : Measure ℝ) ∧
      (∀ E : Set ℝ,MeasurableSet E → (frontier E).Countable →
        Tendsto (frequency E) atTop (𝓝 ((ν : Measure ℝ).real E))) ∧
      (∀ a : ℝ,Tendsto (frequency {a}) atTop (𝓝 0)) := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  have weak := empirical_tendsto hAP hF
  let inst : NullSingletonClass (haarLaw F : Measure ℝ) := ThetaAtomlessHaarResidual.original hAP hF
  refine ⟨haarLaw F,weak,inferInstance,fun _ hm hb => sets weak hm hb,?_⟩
  intro a
  have bd : (frontier ({a} : Set ℝ)).Countable := (countable_singleton a).mono (frontier_subset_closure.trans_eq isClosed_singleton.closure_eq)
  have h := sets weak (measurableSet_singleton a) bd
  rwa [show (haarLaw F : Measure ℝ).real {a}=0 by rw [measureReal_def,measure_singleton,ENNReal.toReal_zero]] at h

#print axioms sets
#print axioms original
end
end Arxiv.«2501.03234».ThetaAtomlessResidualLaw
