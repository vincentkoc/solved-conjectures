import ThetaHardyLatticePrimes

/-! Cubic and higher odd algebraic moments of canonical rows recover the original sum in prime mean square. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaOddRowLatticePrediction
open ThetaHardyMomentCutoff ThetaSignedRowRemainder ThetaSignedHardyPower ThetaHardyBinomialWeights
open ThetaHardyBinomialResidual ThetaHardyBinomialSamples ThetaHardyPowerReflection ThetaDiagonalConstant
open ThetaHardyEndpointPowerSaving ThetaSmoothPredictionErrors ThetaNaturalPrimeMeans ThetaDyadicLaw ThetaPrimeDensity

def oddMoment (j p : ℕ) := ∑ h∈(Ico 1 p).filter Even,((S' h p:ℝ)/p)^(2*(j+1)+1)

theorem raw_eq (p j : ℕ) : moment p (degree 2 j)=oddMoment j p := by
  unfold moment evenRows value oddMoment
  apply sum_congr rfl
  intro h _
  have e : degree 2 j=(↑(2*(j+1):ℕ):ℝ) := by unfold degree;push_cast;ring
  rw [tilt,e,Real.rpow_natCast,(even_two_mul (j+1)).pow_abs,pow_succ,mul_comm]

def error (k p : ℕ) := (S p:ℝ)/p-(log p/2+diagonalConstant+
  ∑ j∈range k,coefficient k j*(oddMoment j p-center (degree 2 j)))

lemma error_eq (k : ℕ) : error k=discrepancy k 2 := by
  funext p
  simp only [discrepancy,actual,raw_eq,error]

theorem primes (hAP : ProgressionMangoldt) : ∃ C : ℝ,0<C ∧
    ∀ k : ℕ,2≤k → ∃ v : ℝ,0<v ∧ v≤C*(k:ℝ)^(-(1/33:ℝ)) ∧
      Tendsto (primeMean (fun p => error k p^2)) atTop (𝓝 v) := by
  obtain ⟨C,hC,H⟩ := ThetaHardyLatticePrimes.original hAP (d:=2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro k hk
  have h := H k hk
  norm_num only [saving,show 2*(1/33:ℝ)/2=1/33 by ring] at h
  simpa only [error_eq] using h

theorem classes (hAP : ProgressionMangoldt) : ∃ C : ℝ,0<C ∧
    ∀ k : ℕ,2≤k → ∀ {q r : ℕ},0<q → r<q → r.Coprime q →
      ∃ (ν : ProbabilityMeasure ℝ) (v : ℝ),classLaw q r (error k) ν ∧ 0<v ∧
        v≤q.totient*(C*(k:ℝ)^(-(1/33:ℝ))) ∧
        Tendsto (progressionMean q r (fun p => error k p^2)) atTop (𝓝 v) := by
  obtain ⟨C,hC,H⟩ := ThetaHardyLatticePrimes.classes hAP (d:=2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro k hk q r hq hr hu
  have h := H k hk hq hr hu
  norm_num only [saving,show 2*(1/33:ℝ)/2=1/33 by ring] at h
  simpa only [error_eq] using h

#print axioms raw_eq
#print axioms primes
#print axioms classes
end Arxiv.«2501.03234».ThetaOddRowLatticePrediction
