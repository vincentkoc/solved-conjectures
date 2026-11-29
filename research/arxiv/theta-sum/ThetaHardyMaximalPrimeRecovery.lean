import ThetaHardyBetaReconstruction
import ThetaHardyUniformPrimeRisk

/-! Beta-product bounds and arbitrary algebraic recovery orders for the original prime-normalized theta statistic. -/
noncomputable section
open Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyMaximalPrimeRecovery
open ThetaHardyDegreeSpacing ThetaHardyBinomialResidual ThetaHardySpacingRisk ThetaHardyEndpointPowerSaving
open ThetaHardyEndpointDenominators ThetaHardyMellinPrimeEndpoint ThetaHardyBinomialCutoffs ThetaProfiniteUnits
open ThetaDyadicLaw ThetaHardyBetaMass ThetaHardyBinomialSamples ThetaNaturalPrimeMeans

theorem classes (hAP : ProgressionMangoldt) : ∃ C : ℝ,0<C ∧
    ∀ (k : ℕ),0<k → ∀ (d : ℝ),0<d → ∀ (q r : ℕ),0<q → r<q → r.Coprime q →
      ∃ v : ℝ,0<v ∧ v≤q.totient*(C*(mass k (saving/d))^2) ∧
        Tendsto (progressionMean q r (fun p => discrepancy k d p^2)) atTop (𝓝 v) := by
  obtain ⟨D,hD,H⟩ := ThetaHardyBetaReconstruction.hilbert
  refine ⟨D^2,sq_pos_of_pos hD,?_⟩
  intro k hk d hd q r hq hr hu
  obtain ⟨L,eq⟩ := formula hAP hq hr hu k hd
  have S := div_pos hd (ThetaHardyUniformLoss.log_pos_at hk)
  obtain ⟨c,hc,B⟩ := ThetaHardySpacingRisk.lower hAP hq hr hu (show 0< spacing k d from S)
  refine ⟨risk q r k d,hc.trans_le (B hk hd le_rfl),?_,L⟩
  rw [eq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have t := (norm_mask q r _).trans ((norm_sub_rev ..).le.trans (H k hk d hd))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) t 2

theorem original (hAP : ProgressionMangoldt) : ∃ C : ℝ,0<C ∧
    ∀ (k : ℕ),0<k → ∀ (d : ℝ),0<d → ∃ v : ℝ,0<v ∧ v≤C*(mass k (saving/d))^2 ∧
      Tendsto (primeMean (fun p => discrepancy k d p^2)) atTop (𝓝 v) := by
  obtain ⟨C,cp,H⟩ := classes hAP
  refine ⟨C,cp,?_⟩
  intro k hk d hd
  simpa only [Nat.totient_one,Nat.cast_one,one_mul,ThetaHardyExtrapolatedPrediction.all_primes] using
    H k hk d hd 1 0 (by decide) (by decide) (by decide)

theorem pointwise {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) :
    ∃ A : G → ℝ,(∀ x,0≤A x) ∧ Integrable (fun x => A x^3) haar ∧
      ∀ᵐ x ∂haar,(∀ n : ℕ,0<n → |ThetaHardyProductIncrements.raw n x-endpoint x|≤A x*(n:ℝ)^(-b)) ∧
        (∀ k : ℕ,0<k → ∀ d : ℝ,0<d → |model k d x-endpoint x|≤A x*(2^b*mass k (b/d))) ∧
        ∀ r k : ℕ,0<r → r≤k → ∀ d : ℝ,0<d →
          |model k d x-endpoint x|≤A x*ThetaHardySimultaneousRecovery.constant b r*spacing k d^r := by
  obtain ⟨A,nn,hi,H⟩ := ThetaHardyMaximalRate.envelope hb h
  refine ⟨A,nn,hi,H.mono (fun x hx => ⟨hx,?_,?_⟩)⟩
  · exact fun k hk d hd => ThetaHardyBetaReconstruction.scalar hb (nn x) hx hk hd
  · exact fun r k hr hk d hd => ThetaHardySimultaneousRecovery.deterministic hr hk hd hb (nn x) hx

#print axioms classes
#print axioms original
#print axioms pointwise
end Arxiv.«2501.03234».ThetaHardyMaximalPrimeRecovery
