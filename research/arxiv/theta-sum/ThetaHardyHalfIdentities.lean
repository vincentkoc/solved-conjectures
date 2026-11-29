import ThetaHardyMassExceptions
import ThetaHardySignedTailMass

/-! Exact half-plus-signed-discrepancy identities for primitive counts and reciprocal masses. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyHalfIdentities
open ThetaHardyFullCharge ThetaHardyExtremeCutoff ThetaHardyQuarterLabels ThetaHardyPredictionPolarity
open ThetaHardySignedLabelWeight ThetaHardyTotalLabelWeight ThetaPrimitiveLayerMass

lemma weight {p H : ℕ} (hp : p.Prime) (h : H<p) (neg : Bool) {z : ℕ × ℕ} (hz : z∈labels H) :
    2*indicator p neg z=1+signValue neg*ThetaHardyWedgeCounts.polarity p z := by
  rcases dichotomy hp h hz with e|e <;> cases neg <;> norm_num [indicator,signValue,e]

theorem count {p H : ℕ} (hp : p.Prime) (h : H<p) (neg : Bool) :
    2*((selected p H neg).card:ℝ)=((labels H).card:ℝ)+signValue neg*countCharge p H := by
  change 2*(((labels H).filter fun z => ThetaHardyWedgeCounts.polarity p z=signValue neg).card:ℝ)=_
  rw [←number_indicator,number,countCharge,card_eq_sum_ones,Nat.cast_sum,mul_sum,mul_sum,←sum_add_distrib]
  exact sum_congr rfl (fun z hz => by simpa using weight hp h neg hz)

theorem mass_eq {p H : ℕ} (hp : p.Prime) (h : H<p) (neg : Bool) :
    2*mass (indicator p neg) H=W H+signValue neg*massCharge p H := by
  unfold W mass massCharge
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have e := congrArg (fun a : ℝ => a/((z.1:ℝ)*z.2)) (weight hp h neg hz)
  push_cast
  linear_combination e

end Arxiv.«2501.03234».ThetaHardyHalfIdentities
#print axioms Arxiv.«2501.03234».ThetaHardyHalfIdentities.count
#print axioms Arxiv.«2501.03234».ThetaHardyHalfIdentities.mass_eq
