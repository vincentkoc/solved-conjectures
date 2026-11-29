import ThetaHardyFixedLatticeRate
import ThetaHardyExtrapolatedPrediction

/-! The all-prime and classwise errors in reconstruction from kd,d>0, converge at a power of the number of moments. -/
noncomputable section
open Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyLatticePrimes
open ThetaHardyBinomialResidual ThetaHardyBinomialCutoffs ThetaHardyFixedLatticeRate
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointDenominators ThetaHardyMellinPrimeEndpoint
open ThetaDyadicLaw ThetaNaturalPrimeMeans ThetaPrimeDensity ThetaHardyEndpointPowerSaving
open ThetaSmoothPredictionErrors

theorem classes (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) : ∃ C : ℝ,0<C ∧
    ∀ k : ℕ,2≤k → ∀ {q r : ℕ},0<q → r<q → r.Coprime q →
      ∃ (ν : ProbabilityMeasure ℝ) (v : ℝ),classLaw q r (discrepancy k d) ν ∧
        0<v ∧ v≤q.totient*(C*(k:ℝ)^(-(2*saving/d))) ∧
        Tendsto (progressionMean q r (fun p => discrepancy k d p^2)) atTop (𝓝 v) := by
  obtain ⟨A,hA,H⟩ := rate hd
  refine ⟨A^2,sq_pos_of_pos hA,?_⟩
  intro k hk q r hq hr hu
  obtain ⟨ν,hν⟩ := ThetaHardyBinomialErrorLaw.original hAP hd k hq hr hu
  obtain ⟨_,_,four⟩ := fourth hAP hd k
  have lim := ThetaRepresentedPrimeRisk.limit hAP hq hr hu (ThetaHardyBinomialResidual.represents hd k) four
  have b : ‖mask q r (endpoint-predictor k hd)‖≤A*(k:ℝ)^(-(saving/d)) :=
    (norm_mask q r _).trans ((norm_sub_rev ..).le.trans (H k hk))
  have S := pow_le_pow_left₀ (norm_nonneg _) b 2
  have e : ((k:ℝ)^(-(saving/d)))^2=(k:ℝ)^(-(2*saving/d)) := by
    rw [←rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    push_cast;ring
  rw [mul_pow,e] at S
  exact ⟨ν,_,hν,ThetaPositivePredictionRisk.positive hν lim,mul_le_mul_of_nonneg_left S (Nat.cast_nonneg _),lim⟩

theorem original (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) : ∃ C : ℝ,0<C ∧
    ∀ k : ℕ,2≤k → ∃ v : ℝ,0<v ∧ v≤C*(k:ℝ)^(-(2*saving/d)) ∧
      Tendsto (primeMean (fun p => discrepancy k d p^2)) atTop (𝓝 v) := by
  obtain ⟨C,hC,H⟩ := classes hAP hd
  refine ⟨C,hC,?_⟩
  intro k hk
  obtain ⟨_,v,_,hv,b,lim⟩ := H k hk (q:=1) (r:=0) (by decide) (by decide) (by decide)
  exact ⟨v,hv,by simpa using b,by simpa only [ThetaHardyExtrapolatedPrediction.all_primes] using lim⟩

#print axioms classes
#print axioms original
end Arxiv.«2501.03234».ThetaHardyLatticePrimes
