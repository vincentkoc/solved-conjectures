import ThetaHardyBoundaryErrors

/-! Finite squeeze with the boundary-scale cutoff and one uniform error for both thin strips. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyBoundaryWindow
open ThetaHardyThinPairs ThetaHardyExtremeCutoff ThetaHardyBoundaryScales ThetaHardyBoundaryErrors
open ThetaHardyMovingBudget ThetaHardyThresholdSandwich

theorem finite {p H b : ℕ} [Fact p.Prime] (odd : p%2=1) (hi : 0<H) (hb : 0<b)
    (bp : b*H<p) (small : 2*H≤p.sqrt) (k : 0<width H) (gap : (cost p:ℝ)*H/p+1/(b:ℝ)≤1)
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
  have pow : 2*L^2<p := by
    have q := Nat.mul_self_le_mul_self small
    have z := Nat.sqrt_le p
    have t := Nat.pow_le_pow_left lh 2
    change L^2≤H^2 at t
    nlinarith only [q,z,t,Nat.mul_pos hi hi]
  have al : allowance L (width H)≤allowance (b*H) (width H) := by
    unfold allowance
    gcongr
  have he := ThetaHardyTrimmedWindow.counts odd k bp l pow ((add_le_add (le_refl ((p:ℝ)/H)) al).trans_lt low)
    (coarse pp hi hb gap) up
  exact ⟨he.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 LB)) _),he.2⟩

#print axioms finite
end Arxiv.«2501.03234».ThetaHardyBoundaryWindow
