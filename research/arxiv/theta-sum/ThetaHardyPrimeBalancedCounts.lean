import ThetaHardyPrimeSignModels
import ThetaHardyBoundarySigns

/-! Each sign has the same density-one asymptotic in the original square-root row count. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPrimeBalancedCounts
open ThetaHardySignedTailCounts ThetaHardyPrimeExceptionFilter ThetaHardyHeightScale ThetaHardyPredictionPolarity

theorem original {t : ℝ} (ht : 4<t) (neg : Bool) :
    Tendsto (fun p : ℕ => ((aboveSign p (t*√(p:ℝ)) neg).card:ℝ)/(√(p:ℝ)*log p)) primes (𝓝 (1/(2*π^2*t))) := by
  have predicted := (ThetaHardyPrimeSignModels.models (show 1≤t by linarith) neg).1
  have err := ThetaHardyBoundarySigns.error odd top ht neg
  have h := err.add predicted
  rw [zero_add] at h
  apply h.congr
  intro p
  change (((aboveSign p (t*√(p:ℝ)) neg).card:ℝ)-(selected p (cap p t) neg).card)/(√(p:ℝ)*log p)+
      ((selected p (cap p t) neg).card:ℝ)/(√(p:ℝ)*log p)=_
  rw [←add_div,sub_add_cancel]

end Arxiv.«2501.03234».ThetaHardyPrimeBalancedCounts
#print axioms Arxiv.«2501.03234».ThetaHardyPrimeBalancedCounts.original
