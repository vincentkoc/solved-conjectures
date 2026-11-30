import ThetaPairwiseOptimalFits
import ThetaConductorTailCertificate

/-! The second residue coordinate removes an entire logarithm from the optimal mean-square error. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPairwiseRiskComparison
open ThetaPairwiseFourierLoss (floorRisk)
open ThetaHardyConductorProjection (omitted)
open ThetaPairwiseResidueTables (level)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaPrimeDivisibleMass (constantSum)
open ThetaConductorModelMean (coefficient)
open ThetaLCMPredictionLimit (scale)
open ThetaDisjointPrimeCofactors (missing)

theorem additive (hAP : ProgressionMangoldt) :
    Tendsto (fun h : ℕ => log h*floorRisk h/omitted h) atTop (𝓝 (constantSum/coefficient)) := by
  have pos : 0<coefficient := lt_trans (by norm_num : (0:ℝ)<1085/1000) ThetaConductorTailCertificate.original.1
  have L := (ThetaPairwiseOptimalFits.original hAP).div
    (ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance hAP).1) pos.ne'
  apply L.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with h hh
  have nz : (h:ℝ)≠0 := (Nat.cast_pos.mpr hh).ne'
  change (((h:ℝ)*log h)*floorRisk h)/(h*omitted h)=_
  rw [mul_assoc,mul_div_mul_left _ _ nz]

theorem unrestricted (hAP : ProgressionMangoldt) :
    Tendsto (fun h : ℕ => floorRisk h/missing (level h)) atTop (𝓝 1) := by
  have nz := ThetaPrimeDivisibleMass.positive.ne'
  have L := (ThetaPairwiseOptimalFits.original hAP).div (ThetaLCMPredictionLimit.original hAP) nz
  rw [div_self nz] at L
  apply L.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with h hh
  exact mul_div_mul_left _ _ (ThetaLCMPredictionLimit.scale_pos hh).ne'

end Arxiv.«2501.03234».ThetaPairwiseRiskComparison
#print axioms Arxiv.«2501.03234».ThetaPairwiseRiskComparison.additive
#print axioms Arxiv.«2501.03234».ThetaPairwiseRiskComparison.unrestricted
