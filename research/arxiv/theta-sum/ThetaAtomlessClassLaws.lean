import ThetaAtomlessResidualLaw
import ThetaContinuousResidualCDF
import ThetaClassResidualLaws

/-! Every reduced progression has an atomless law for the signed residual, a strictly
increasing continuous CDF, and relative prime frequencies at every interval endpoint. -/
namespace Arxiv.«2501.03234».ThetaAtomlessClassLaws
open Filter Topology Set MeasureTheory ProbabilityTheory ThetaProfiniteUnits ThetaPrimeLaw
open ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaShortConditionalLaw ThetaConditionalHaar
open ThetaPrimeDensity ThetaDyadicLaw
noncomputable section

theorem restricted (F : G →₁[haar] ℝ) [NullSingletonClass (haarLaw F : Measure ℝ)] {q r : ℕ}
    (hc : haar (fibre q r)≠0) : NullSingletonClass (law F hc : Measure ℝ) := by
  have m := (Lp.stronglyMeasurable F).measurable
  constructor;intro a
  have z := measure_singleton (μ:=(haarLaw F : Measure ℝ)) a
  change (Measure.map (fun x => F x) haar) {a}=0 at z
  change (Measure.map (fun x => F x) (cond haar (fibre q r))) {a}=0
  rw [Measure.map_apply m (measurableSet_singleton a)] at z ⊢
  exact cond_absolutelyContinuous z

def frequency (q r : ℕ) (E : Set ℝ) (X : ℕ) : ℝ := by
  classical
  let s := primeSet (fun n => n%q=r) X
  exact (s.filter (fun p => (S p:ℝ)/p-Real.log p/2∈E)).card/(s.card:ℝ)

theorem sets (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0 < q) (hr : r < q) (hu : r.Coprime q)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {E : Set ℝ} (me : MeasurableSet E)
    (bd : (frontier E).Countable) :
    Tendsto (frequency q r E) atTop (𝓝 ((law F (positive hAP hq hr hu) : Measure ℝ).real E)) := by
  classical
  let ν := law F (positive hAP hq hr hu)
  let inst : NullSingletonClass (haarLaw F : Measure ℝ) := ThetaAtomlessHaarResidual.original hAP hF
  let ic : NullSingletonClass (ν : Measure ℝ) := restricted F _
  have H := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ThetaClassResidualLaws.ordinary hAP hq hr hu hF) (bd.measure_zero (ν : Measure ℝ))
  apply ((ENNReal.tendsto_toReal (measure_ne_top (ν : Measure ℝ) E)).comp H).congr'
  filter_upwards [class_nonempty hAP hq hu hr] with X hx
  change (progressionLaw q r residual X : Measure ℝ).real E=_
  rw [←integral_indicator_one me,progression_integral hx residual (measurable_one.indicator me)]
  simp only [progressionMean,indicator_apply,Pi.one_apply,Finset.sum_boole,frequency,ThetaCharacterPrimeMeans.residual]

theorem original (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0 < q) (hr : r < q) (hu : r.Coprime q) :
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (progressionLaw q r (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν) ∧
      NullSingletonClass (ν : Measure ℝ) ∧ Continuous (cdf (ν : Measure ℝ)) ∧
      StrictMono (cdf (ν : Measure ℝ)) ∧
      (∀ E : Set ℝ,MeasurableSet E → (frontier E).Countable →
        Tendsto (frequency q r E) atTop (𝓝 ((ν : Measure ℝ).real E))) := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  let ν := law F (positive hAP hq hr hu)
  let inst : NullSingletonClass (haarLaw F : Measure ℝ) := ThetaAtomlessHaarResidual.original hAP hF
  let ic : NullSingletonClass (ν : Measure ℝ) := restricted F _
  have C := ThetaContinuousResidualCDF.original (ν : Measure ℝ) (fun y _ hd => ThetaClassResidualLaws.full_support hAP hq hr hu hF y hd)
  exact ⟨ν,ThetaClassResidualLaws.ordinary hAP hq hr hu hF,ic,C.1,C.2,fun _ h b => sets hAP hq hr hu hF h b⟩

#print axioms restricted
#print axioms sets
#print axioms original
end
end Arxiv.«2501.03234».ThetaAtomlessClassLaws
