import ThetaHardyRowPrediction
import ThetaHardyTrimmedInjection

/-! The common high-row core controls prediction errors after deleting both coordinate strips. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyTrimmedPrediction
open ThetaHardyExtremeCutoff ThetaExtremeHardyLabels ThetaPrimitiveHardyInjection
open ThetaHardyThresholdSandwich ThetaHardyThinPairs ThetaHardyBoundaryScales
open ThetaHardyBoundaryErrors ThetaHardyMovingBudget ThetaHardyRowPrediction

theorem finite {p H : ℕ} [Fact p.Prime] (odd : p%2=1) (h : 0<H) (Hp : H<p) (inj : 2*(H/width H)^2<p)
    {y : ℝ} (comp : y≤(p:ℝ)/H) (k : 0<width H) (e : err p H 1<1) (l : 0< inner H (err p H 1)) :
    let L := inner H (err p H 1)
    disagreement (above p y) (predicted p H)+2*(labels L).card ≤
      (above p y).card+(labels H).card+4*H*width H := by
  intro L
  have pp := (Fact.out : p.Prime).pos
  have c : 0<allowance (1*H) (width H) := by unfold allowance;positivity
  obtain ⟨le,gap,_⟩ := gaps pp h c e l
  change L≤H at le
  change (p:ℝ)/H+allowance (1*H) (width H)<(p:ℝ)/L at gap
  rw [one_mul] at gap
  have al : allowance L (width H)≤allowance H (width H) := by unfold allowance;gcongr
  let J := labels L \ thin L (width H)
  have incl : J⊆labels H := fun _ u => ThetaPrimitiveLayerMass.nested le (mem_sdiff.mp u).1
  have ca : J.image (rowIndex p)⊆above p y :=
    ThetaHardyTrimmedWindow.inside odd k (le.trans_lt Hp) ((add_le_add comp al).trans_lt gap)
  have cb := image_subset_image (f:=rowIndex p) incl
  have u := shared ca cb
  have pow : 2*(L/width H)^2<p := (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.div_le_div_right le) 2)).trans_lt inj
  rw [card_image_of_injOn (ThetaHardyTrimmedInjection.trimmed k (le.trans_lt Hp) pow)] at u
  have im : ((labels H).image (rowIndex p)).card≤(labels H).card := card_image_le
  have sub : thin L (width H)⊆labels L := filter_subset ..
  have dec : J.card+(thin L (width H)).card=(labels L).card := card_sdiff_add_card_eq_card sub
  have th := (size L (width H)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 le))
  rw [predicted_prime]
  nlinarith only [u,dec,th,im]


end Arxiv.«2501.03234».ThetaHardyTrimmedPrediction
#print axioms Arxiv.«2501.03234».ThetaHardyTrimmedPrediction.finite
