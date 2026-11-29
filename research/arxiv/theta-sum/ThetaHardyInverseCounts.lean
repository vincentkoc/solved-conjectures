import ThetaHardyBoundaryWindow
import ThetaHardyInverseWindow
import ThetaHardyTrimmedInjection

/-! Finite squeeze with the boundary-scale cutoff and one uniform error for both thin strips. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyInverseCounts
open ThetaHardyThinPairs ThetaHardyExtremeCutoff ThetaHardyBoundaryScales ThetaHardyBoundaryErrors
open ThetaHardyMovingBudget ThetaHardyThresholdSandwich

open ThetaExtremeHardyLabels

theorem finite {p H b : ℕ} [Fact p.Prime] (odd : p%2=1) (hi : 0<H) (hb : 0<b)
    (bp : b*H<p) (small : 2*(H/width H)^2<p) (k : 0<width H) (coarse : ThetaHardyInverseWindow.covers p (b*H) ((p:ℝ)/H))
    (smallerr : err p H b<1) (pos : 0< inner H (err p H b)) :
    (labels (inner H (err p H b))).card ≤ (above p ((p:ℝ)/H)).card+2*(b*H)*width H ∧
    (above p ((p:ℝ)/H)).card≤(labels (ThetaHardyMovingBudget.outer H (err p H b))).card+2*(b*H)*width H := by
  let L := inner H (err p H b)
  have pp := (Fact.out : p.Prime).pos
  have C : 0<allowance (b*H) (width H) := by unfold allowance;positivity
  obtain ⟨lh,low,up⟩ := gaps pp hi C smallerr pos
  have HB := Nat.le_mul_of_pos_left H hb
  have LB : L≤b*H := lh.trans HB
  have l : L<p := LB.trans_lt bp
  have pow : 2*(L/width H)^2<p := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.div_le_div_right lh) 2)).trans_lt small
  have al : allowance L (width H)≤allowance (b*H) (width H) := by
    unfold allowance
    gcongr
  have lowBound := card_le_card (ThetaHardyTrimmedWindow.inside odd k l ((add_le_add (le_refl ((p:ℝ)/H)) al).trans_lt low))
  rw [card_image_of_injOn (ThetaHardyTrimmedInjection.trimmed k l pow)] at lowBound
  have dec := card_sdiff_add_card_eq_card (show thin L (width H)⊆labels L from filter_subset ..)
  have thinBound := (size L (width H)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 LB))
  have upper := card_le_card (ThetaHardyInverseWindow.outside odd k bp coarse up)
  refine ⟨?_,upper.trans ((card_union_le ..).trans (Nat.add_le_add card_image_le (card_image_le.trans (ThetaHardyInverseWindow.strip_size ..))))⟩
  change (labels L).card≤_
  omega

#print axioms finite
end Arxiv.«2501.03234».ThetaHardyInverseCounts
