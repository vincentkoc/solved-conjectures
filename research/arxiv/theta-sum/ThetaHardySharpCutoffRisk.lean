import ThetaHardyReciprocalRisk
import ThetaHardyReciprocalPeriods
import ThetaHardyAdditiveRisk

/-! The actual signed Hardy cutoff pays at least the variance of all primitive conductors above its cutoff. -/
noncomputable section
open Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySharpCutoffRisk
open ThetaHardyReciprocalPeriods (terms)
open ThetaHardyConductorProjection (omitted)
open ThetaHardyAdditiveRisk (penalty)
open ThetaHardyEndpointDenominators (endpoint)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaConductorModelMean (coefficient)

theorem exact (hAP : ProgressionMangoldt) (h : ℕ) :
    ‖cutoff h-endpoint‖^2=omitted h+penalty h (terms h) := by
  have lim := ThetaHardyAdditiveRisk.exact_risk (ThetaHardyReciprocalPeriods.period h) hAP
  simp only [ThetaHardyReciprocalPeriods.total] at lim
  exact tendsto_nhds_unique (ThetaHardyReciprocalRisk.original_risk hAP h) lim

theorem lower (hAP : ProgressionMangoldt) (h : ℕ) : omitted h≤‖cutoff h-endpoint‖^2 := by
  rw [exact hAP h]
  exact le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))

theorem scaled (hAP : ProgressionMangoldt) {c : ℝ} (hc : c<coefficient) :
    ∀ᶠ h : ℕ in atTop,c<(h:ℝ)*‖cutoff h-endpoint‖^2 := by
  have lim := ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance hAP).1
  filter_upwards [lim.eventually_const_lt hc] with h bound
  exact bound.trans_le (mul_le_mul_of_nonneg_left (lower hAP h) (Nat.cast_nonneg h))

theorem original (hAP : ProgressionMangoldt) {c : ℝ} (hc : c<coefficient) :
    ∀ᶠ h : ℕ in atTop,∀ᶠ X : ℕ in atTop,
      c<(h:ℝ)*primeMean (fun p => (ThetaHardyFixedBudgetModel.error h p)^2) X := by
  filter_upwards [scaled hAP hc,eventually_gt_atTop 0] with h lo pos
  exact ((ThetaHardyFixedBudgetRisk.original hAP pos).const_mul (h:ℝ)).eventually_const_lt lo

end Arxiv.«2501.03234».ThetaHardySharpCutoffRisk
#print axioms Arxiv.«2501.03234».ThetaHardySharpCutoffRisk.exact
#print axioms Arxiv.«2501.03234».ThetaHardySharpCutoffRisk.original
