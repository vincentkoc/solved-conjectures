import ThetaHardyBinomialRate
import ThetaHardyBinomialErrorLaw
import ThetaRepresentedPrimeRisk
import ThetaPositivePredictionRisk

/-! Binomial reconstruction gives arbitrarily high orders of prime mean square accuracy for the original signed sum. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyExtrapolatedPrediction
open ThetaHardyBinomialCutoffs ThetaHardyBinomialRate ThetaHardyBinomialResidual
open ThetaHardyEndpointDenominators ThetaHardyMellinPrimeEndpoint ThetaHardyEndpointPrimeSquares
open ThetaHardyHyperbolicEndpoint ThetaHardyEndpointIdentification ThetaNaturalPrimeMeans ThetaDyadicLaw
open ThetaSmoothPredictionErrors ThetaPrimeDensity

lemma all_primes (f : ℕ → ℝ) : progressionMean 1 0 f=primeMean f := by
  funext X
  simp [progressionMean,primeMean,primeSet,Nat.mod_one,Nat.primesLE_card_eq_primeCounting]

theorem classes (hAP : ProgressionMangoldt) {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ,0<C ∧ ∀ d : ℝ,0<d → ∀ {q r : ℕ},0<q → r<q → r.Coprime q →
      ∃ (ν : ProbabilityMeasure ℝ) (v : ℝ),classLaw q r (discrepancy k d) ν ∧
        0<v ∧ v≤q.totient*(C*d^(2*k)) ∧
        Tendsto (progressionMean q r (fun p => discrepancy k d p^2)) atTop (𝓝 v) := by
  obtain ⟨A,hA,ha⟩ := rate hk
  refine ⟨A^2,sq_pos_of_pos hA,?_⟩
  intro d hd q r hq hr hu
  obtain ⟨ν,law⟩ := ThetaHardyBinomialErrorLaw.original hAP hd k hq hr hu
  obtain ⟨M,_,H⟩ := fourth hAP hd k
  have lim := ThetaRepresentedPrimeRisk.limit hAP hq hr hu (ThetaHardyBinomialResidual.represents hd k) H
  have b : ‖mask q r (endpoint-predictor k hd)‖≤A*d^k := (norm_mask q r (endpoint-predictor k hd)).trans (by rw [norm_sub_rev];exact ha d hd)
  have b2 := pow_le_pow_left₀ (norm_nonneg _) b 2
  rw [mul_pow,←pow_mul,Nat.mul_comm k 2] at b2
  exact ⟨ν,_,law,ThetaPositivePredictionRisk.positive law lim,mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg _),lim⟩

theorem original (hAP : ProgressionMangoldt) {k : ℕ} (hk : 0<k) :
    ∃ C : ℝ,0<C ∧ ∀ d : ℝ,0<d → ∃ v : ℝ,0<v ∧ v≤C*d^(2*k) ∧
      Tendsto (primeMean (fun p => discrepancy k d p^2)) atTop (𝓝 v) := by
  obtain ⟨C,hC,H⟩ := classes hAP hk
  refine ⟨C,hC,?_⟩
  intro d hd
  obtain ⟨_,v,_,hv,b,t⟩ := H d hd (q:=1) (r:=0) (by decide) (by decide) (by decide)
  exact ⟨v,hv,by simpa using b,by simpa only [all_primes] using t⟩

#print axioms classes
#print axioms original
end Arxiv.«2501.03234».ThetaHardyExtrapolatedPrediction
