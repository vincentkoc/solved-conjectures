import ThetaHardyAbsoluteTailMass
import ThetaHardySignedLabelWeight

/-! From the weighted primitive labels to the positive and negative subtotals of the original sum. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailMass
open ThetaHardyThresholdSandwich ThetaHardySignedTailCounts ThetaHardyWedgeCounts
open ThetaHardyQuarterLabels ThetaHardySignedLabelWeight ThetaHardyExtremeCutoff ThetaHardyTotalLabelWeight
open ThetaHardyLargeRowMass ThetaHardyAbsoluteTailMass ThetaExtremeHardyLabels
open ThetaPrimitiveLayerMass ThetaPrimitiveHardyInjection ThetaHyperbolaLogMass

def part (p : ℕ) (y : ℝ) (neg : Bool) : ℝ := ∑ h∈aboveSign p y neg,magnitude p h
def share (p H : ℕ) (neg : Bool) : ℝ := part p ((p:ℝ)/H) neg/subtotal p ((p:ℝ)/H)

theorem compare {p L : ℕ} [Fact p.Prime] (hp : p%2=1) (hL : L≤p.sqrt) (hc : 2*L^2<p)
    (neg : Bool) {y : ℝ} (hy : y+cost p<(p:ℝ)/L) :
    mass (indicator p neg) L-allowance p L≤part p y neg := by
  let A := (labels L).filter fun z => polarity p z=signValue neg
  have sub : A⊆labels L := filter_subset ..
  have sel := selected_set hp hL hy neg A (fun _ h => mem_filter.mp h)
  have h1 := (abs_le.mp (subset_error hp hL hc sub)).1
  have h2 : (∑ h∈A.image (rowIndex p),magnitude p h)≤part p y neg :=
    sum_le_sum_of_subset_of_nonneg sel (fun _ _ _ => by unfold magnitude;positivity)
  have eq : mass (indicator p neg) L=∑ z∈A,(1:ℝ)/(z.1*z.2:ℕ) := by
    unfold mass A
    rw [sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : polarity p z=signValue neg <;> simp [indicator,h]
  have ni : (A.card:ℝ)≤(labels L).card := by exact_mod_cast card_le_card sub
  unfold allowance
  rw [eq]
  linarith only [h1,h2,mul_le_mul_of_nonneg_right ni (by positivity : 0≤(cost p:ℝ)/p)]

theorem both (p : ℕ) {y : ℝ} (hy : 0≤y) (neg : Bool) :
    part p y neg+part p y (!neg)=subtotal p y := by
  cases neg <;> simp only [part,subtotal,above,aboveSign,sum_filter,signValue,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_true,if_false,one_mul,neg_one_mul,←sum_add_distrib]
  all_goals
    apply sum_congr rfl
    intro h _
    by_cases a : y<(S' h p:ℝ) <;> by_cases b : y< -(S' h p:ℝ) <;>
      simp [lt_abs,a,b] <;> linarith

#print axioms compare
#print axioms both
end Arxiv.«2501.03234».ThetaHardySignedTailMass
