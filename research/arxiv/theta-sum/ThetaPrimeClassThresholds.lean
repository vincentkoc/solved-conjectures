import ThetaPrimeClassDistanceScale
import ThetaUniformClassCDF
import ThetaAtomlessClassLaws

/-! Actual class-relative prime frequencies approach the all-prime frequencies uniformly
over every reduced residue and every real threshold, with the sample limit taken first. -/
namespace Arxiv.«2501.03234».ThetaPrimeClassThresholds
open Filter Finset Topology Set MeasureTheory ProbabilityTheory ThetaProfiniteUnits ThetaPrimeLaw
open ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaDyadicLaw ThetaPrimeDensity ThetaShortConditionalLaw
open ThetaPrimeAmplitudeLimit
noncomputable section

theorem weak {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (h : Tendsto μ atTop (𝓝 ν))
    {r : ℝ} (hr : 0 < r) : ∀ᶠ X : ℕ in atTop,levyProkhorovDist (μ X : Measure ℝ) ν < r := by
  have H := LevyProkhorov.continuous_ofMeasure_probabilityMeasure.continuousAt.tendsto.comp h
  exact Metric.tendsto_nhds.mp H r hr

theorem class_count {q r X : ℕ} (h : (primeSet (fun n => n%q=r) X).Nonempty) (x : ℝ) :
    cdf (progressionLaw q r residual X : Measure ℝ) x=ThetaAtomlessClassLaws.frequency q r (Iic x) X := by
  classical
  rw [cdf_eq_real,←integral_indicator_one measurableSet_Iic,progression_integral h residual (measurable_one.indicator measurableSet_Iic)]
  simp only [progressionMean,indicator_apply,Pi.one_apply,Finset.sum_boole,ThetaAtomlessClassLaws.frequency,ThetaCharacterPrimeMeans.residual]
  congr 2

theorem global_count {X : ℕ} (hx : 2 ≤ X) (x : ℝ) :
    cdf (empirical residual X : Measure ℝ) x=ThetaAtomlessResidualLaw.frequency (Iic x) X := by
  rw [cdf_eq_real,empirical_real_set hx residual measurableSet_Iic];rfl

theorem original (hAP : ProgressionMangoldt) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ q : ℕ in primes,∀ᶠ X : ℕ in atTop,∀ r : ℕ,r<q → r.Coprime q → ∀ x : ℝ,
      |ThetaAtomlessClassLaws.frequency q r (Iic x) X-ThetaAtomlessResidualLaw.frequency (Iic x) X| < ε := by
  classical
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  let ν := haarLaw F
  let inst : NullSingletonClass (ν : Measure ℝ) := ThetaAtomlessHaarResidual.original hAP hF
  have C := (ThetaContinuousResidualCDF.original (ν : Measure ℝ) (fun y _ hd => ThetaFullResidualSupport.full_support hAP hF y hd)).1
  obtain ⟨δ,hd,K⟩ := ThetaUniformClassCDF.nearby (ν : Measure ℝ) C (half_pos he)
  have G := weak (empirical_tendsto hAP hF) hd
  have Q := ThetaPrimeClassDistanceScale.small.eventually_lt_const (half_pos hd)
  rw [primes,eventually_inf_principal] at Q ⊢
  filter_upwards [Q] with q hq pr
  let instq : NeZero q := ⟨pr.ne_zero⟩
  have each (r : ℕ) (hr : r∈range q) : ∀ᶠ X : ℕ in atTop,r.Coprime q → ∀ x : ℝ,
      |cdf (progressionLaw q r residual X : Measure ℝ) x-cdf (ν : Measure ℝ) x| < ε/2 ∧
        cdf (progressionLaw q r residual X : Measure ℝ) x=ThetaAtomlessClassLaws.frequency q r (Iic x) X := by
    by_cases hu : r.Coprime q
    · have hr' := mem_range.mp hr
      let u := ZMod.unitOfCoprime r hu
      have e : (u:ZMod q).val=r := by change (r:ZMod q).val=r;rw [ZMod.val_natCast,Nat.mod_eq_of_lt hr']
      let μ := law F (positive hAP pr.pos hr' hu)
      have L : levyProkhorovDist (μ : Measure ℝ) ν ≤ ThetaPrimeClassLawDistance.bound q := by
        have T := ThetaPrimeClassLawDistance.original hAP hF pr u
        simpa only [e] using T
      have T := weak (ThetaClassResidualLaws.ordinary hAP pr.pos hr' hu hF) (half_pos hd)
      filter_upwards [T,class_nonempty hAP pr.pos hu hr'] with X t n _
      intro x
      refine ⟨K _ ((levyProkhorovDist_triangle _ (μ : Measure ℝ) ν).trans_lt ?_) x,class_count n x⟩
      change levyProkhorovDist (progressionLaw q r residual X : Measure ℝ) μ+levyProkhorovDist (μ : Measure ℝ) ν < δ
      linarith only [t,L,hq pr]
    · exact Eventually.of_forall fun _ k => (hu k).elim
  filter_upwards [(eventually_all_finset (range q)).mpr each,G,eventually_ge_atTop 2] with X h g hX
  intro r hr hu x
  obtain ⟨U,E⟩ := h r (mem_range.mpr hr) hu x
  have V := K _ g x
  rw [E] at U
  rw [global_count hX x] at V
  exact (abs_sub_le _ (cdf (ν : Measure ℝ) x) _).trans_lt (by rw [abs_sub_comm (cdf (ν : Measure ℝ) x)];linarith only [U,V])

#print axioms weak
#print axioms class_count
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeClassThresholds
