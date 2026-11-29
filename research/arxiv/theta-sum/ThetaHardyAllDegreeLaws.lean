import ThetaHardyAllDegreeHolder
import ThetaHardyHolderLaws
import ThetaHardyDegreeFrequencies

/-! Hölder concentration of the signed Hardy moments on all primes and in each reduced class. -/
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Set
namespace Arxiv.«2501.03234».ThetaHardyAllDegreeLaws
open ThetaPrimeLaw ThetaHardyPowerPrimeLaw ThetaHardyAtomlessDegrees ThetaShortConditionalLaw
open ThetaHardyDegreeFrequencies ThetaDyadicLaw ThetaSignedHardyPower ThetaNaturalPrimeMeans
open ThetaHardyAllDegreeHolder

theorem concentration {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧
      (∀ t r : ℝ, 0 ≤ r → (haarLaw (markL1 hd) : Measure ℝ).real (Metric.closedBall t r)
        ≤ C * r ^ exponent d) ∧
      ∀ (hAP : ProgressionMangoldt) {q a : ℕ} (hq : 0 < q) (ha : a < q) (hu : a.Coprime q)
        (t r : ℝ), 0 ≤ r → (law (markL1 hd) (positive hAP hq ha hu) : Measure ℝ).real
        (Metric.closedBall t r) ≤ q.totient * (C * r ^ exponent d) := by
  obtain ⟨C,hC,H⟩ := holder hd
  have G (t r : ℝ) (hr : 0 ≤ r) := (ThetaHardyHolderLaws.mapped hd t r).le.trans (H t r hr)
  exact ⟨C,hC,G,fun hAP _ _ hq ha hu t r hr =>
    (ThetaHardyHolderLaws.restriction_le _ hAP hq ha hu Metric.isClosed_closedBall.measurableSet).trans
      (mul_le_mul_of_nonneg_left (G t r hr) (Nat.cast_nonneg _))⟩

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0 < d) :
    ∃ (ν : ProbabilityMeasure ℝ) (C : ℝ), 0 < C ∧
      Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) ∧ NullSingletonClass (ν : Measure ℝ) ∧
      ∀ t r : ℝ, 0 ≤ r → (ν : Measure ℝ).real (Metric.closedBall t r) ≤ C * r ^ exponent d := by
  obtain ⟨C,hC,G,_⟩ := concentration hd
  exact ⟨haarLaw (markL1 hd),C,hC,ThetaHardyPowerPrimeLaw.weak hAP hd,
    atomless hd (ThetaHardyAllDegreeHolder.outside hd),G⟩

theorem classes (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q a : ℕ}, 0 < q → a < q → a.Coprime q →
      ∃ ν : ProbabilityMeasure ℝ, Tendsto (progressionLaw q a (fun p => moment p d)) atTop (𝓝 ν) ∧
        (∀ E : Set ℝ, MeasurableSet E → (frontier E).Countable →
          Tendsto (frequency q a d E) atTop (𝓝 ((ν : Measure ℝ).real E))) ∧
        ∀ s t : ℝ, s ≤ t → cdf (ν : Measure ℝ) t - cdf (ν : Measure ℝ) s
          ≤ q.totient * (C * (t-s) ^ exponent d) := by
  obtain ⟨C,hC,_,A⟩ := concentration hd
  refine ⟨C,hC,fun hq ha hu => ⟨law (markL1 hd) (positive hAP hq ha hu),
    ordinary hAP hq ha hu (ThetaHardyPowerPrimeLaw.represents hd),
    fun _ m b => ThetaHardyDegreeFrequencies.original hAP hq ha hu hd
      (ThetaHardyAllDegreeHolder.outside hd) m b,?_⟩⟩
  intro s t hst
  exact (ThetaHardyHolderLaws.cdf_increment _ hst).trans (A hAP hq ha hu s _ (sub_nonneg.mpr hst))

#print axioms concentration
#print axioms original
#print axioms classes
end Arxiv.«2501.03234».ThetaHardyAllDegreeLaws
