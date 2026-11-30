import ThetaHardySmoothDensity
import ThetaHardyPrimeLawDecay
import ThetaHardyDegreeFrequencies

/-! Compactly supported smooth densities of the original signed-power prime laws in every fixed reduced class. -/
noncomputable section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology ContDiff
namespace Arxiv.«2501.03234».ThetaHardySmoothPrimeLaws
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPowerPrimeLaw ThetaPrimeLaw
open ThetaHardyLawFourierSamples ThetaHardyPrimeLawDecay ThetaConditionalHaar ThetaShortConditionalLaw
open ThetaNaturalPrimeMeans ThetaDyadicLaw ThetaSignedHardyPower

def SmoothDensity (μ : Measure ℝ) := ∃ k : ℝ → ℝ,ContDiff ℝ ∞ k ∧ (∀ x,0≤k x) ∧ HasCompactSupport k ∧
  μ=volume.withDensity (fun x => ENNReal.ofReal (k x))

theorem distributions {d : ℝ} (hd : 0<d) : SmoothDensity (ThetaHardyLawFourierSamples.law hd) ∧
    ∀ (q r : ℕ),0<q → ∀ hc : haar (fibre q r)≠0,SmoothDensity (ThetaShortConditionalLaw.law (markL1 hd) hc).toMeasure := by
  obtain ⟨c,cp,global,classes⟩ := frequencies hd
  let K := Set.range (mark d)
  have compact : IsCompact K := isCompact_range (continuous_mark hd)
  have supp : ThetaHardyLawFourierSamples.law hd Kᶜ=0 := ThetaHardyPowerLawSymmetry.compact_support hd
  have ac := ThetaHardySquareDensity.absolutelyContinuous hd
  have a : 0<(1+d)⁻¹ := by positivity
  constructor
  · exact ThetaHardySmoothDensity.density _ ac compact supp a cp global
  · intro q r hq hc
    have res := restriction hd hc
    exact ThetaHardySmoothDensity.density _ (res.trans ac) compact (res supp) a cp (classes q r hq hc)

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) :
    ∃ ν : ProbabilityMeasure ℝ,SmoothDensity ν.toMeasure ∧
      Tendsto (empirical (fun p => moment p d)) atTop (𝓝 ν) :=
  ⟨haarLaw (markL1 hd),(distributions hd).1,ThetaHardyPowerPrimeLaw.weak hAP hd⟩

theorem classes (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) {q r : ℕ}
    (hq : 0<q) (hr : r<q) (hu : r.Coprime q) : ∃ ν : ProbabilityMeasure ℝ,SmoothDensity ν.toMeasure ∧
      Tendsto (progressionLaw q r (fun p => moment p d)) atTop (𝓝 ν) :=
  ⟨_,(distributions hd).2 q r hq (positive hAP hq hr hu),
    ThetaHardyDegreeFrequencies.ordinary hAP hq hr hu (ThetaHardyPowerPrimeLaw.represents hd)⟩

#print axioms distributions
#print axioms original
#print axioms classes
end Arxiv.«2501.03234».ThetaHardySmoothPrimeLaws
