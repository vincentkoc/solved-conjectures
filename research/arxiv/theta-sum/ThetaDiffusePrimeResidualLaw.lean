import ThetaQuantitativeDiffuseMass
import ThetaDiffuseSubmeasure
import ThetaPredictionConstantCertificate
import ThetaPrimeResidualLaw

/-! At least the ratio of the prime-conductor energy to the prime-divisible energy is diffuse in the weak law of the canonical prime residual. -/
namespace Arxiv.«2501.03234».ThetaDiffusePrimeResidualLaw
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeDivisibleMass ThetaPrimeConductorProduct
noncomputable section

def fraction := constant/constantSum

theorem numerical : 8622/10000 < fraction := by
  apply (lt_div_iff₀ ThetaPrimeDivisibleMass.positive).mpr
  linarith only [ThetaPrimeProductNumerical.original.1,ThetaPredictionConstantCertificate.original.2]

theorem representative (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    (∀ s : Set ℝ,s.Countable → fraction ≤ (haarLaw F : Measure ℝ).real sᶜ) ∧
    ∃ μ : Measure ℝ,μ ≤ (haarLaw F : Measure ℝ) ∧ NullSingletonClass μ ∧ fraction ≤ μ.real univ := by
  let ν := (haarLaw F : Measure ℝ)
  have H (s : Finset ℝ) : ν.real s+fraction ≤ 1 := by
    have V := ThetaQuantitativeDiffuseMass.finite hAP hF s
    change fraction ≤ ν.real (s:Set ℝ)ᶜ at V
    rw [measureReal_compl s.measurableSet,probReal_univ] at V
    linarith only [V]
  have C : ∀ s : Set ℝ,s.Countable → fraction ≤ ν.real sᶜ := fun _ h => ThetaDiffuseSubmeasure.countable _ H h
  exact ⟨C,ThetaDiffuseSubmeasure.diffuse _ C⟩

theorem original (hAP : ProgressionMangoldt) :
    ∃ ν : ProbabilityMeasure ℝ,
      Tendsto (empirical (fun p : ℕ => (S p:ℝ)/p-Real.log p/2)) atTop (𝓝 ν) ∧
      (∀ s : Set ℝ,s.Countable → fraction ≤ (ν : Measure ℝ).real sᶜ) ∧
      ∃ μ : Measure ℝ,μ ≤ (ν : Measure ℝ) ∧ NullSingletonClass μ ∧ fraction ≤ μ.real univ := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  exact ⟨haarLaw F,empirical_tendsto hAP hF,representative hAP hF⟩

#print axioms numerical
#print axioms representative
#print axioms original
end
end Arxiv.«2501.03234».ThetaDiffusePrimeResidualLaw
