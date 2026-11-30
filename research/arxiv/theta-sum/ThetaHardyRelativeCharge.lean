import ThetaHardyRelativeMovingCutoff
import ThetaHardyUniformMovingCharge

/-! Relative main term for signed reciprocal labels at every escaping cutoff. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRelativeCharge
open ThetaHardyLabelMoment (weighted)
open ThetaHardyFullCharge
open ThetaHardySignedTailMesh (axisWeight)
open ThetaHardyPrimeDensityFilter

theorem original {B : ℝ} (b : 0<B) {H : ℕ → ℕ} (G : Tendsto H ordinary atTop)
    (cap : ∀ᶠ p in ordinary,(H p:ℝ)≤B*√(p:ℝ)) :
    Tendsto (fun p => massCharge p (H p)/(1+log (H p:ℝ))) ordinary (𝓝 (1/2)) := by
  have L := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp G)
  have D : Tendsto (fun p => 1+log (H p:ℝ)) ordinary atTop := tendsto_const_nhds.add_atTop L
  have ax := ((ThetaHardyPowerHeightAxis.centered.comp G).sub_const (1/2:ℝ)).div_atTop D
  have total := (ax.add (ThetaHardyRelativeMovingCutoff.original b G cap)).add_const (1/2:ℝ)
  norm_num only [zero_add] at total
  apply total.congr'
  filter_upwards [G.eventually_gt_atTop 0] with p pos
  have h : 0<1+log (H p:ℝ) := by linarith only [log_nonneg (show (1:ℝ)≤H p by exact_mod_cast pos)]
  change (axisWeight (H p)-log (H p:ℝ)/2-1/2)/(1+log (H p:ℝ))+weighted (H p) (H p) p/(1+log (H p:ℝ))+1/2=_
  rw [mass_eq]
  unfold axisWeight
  field_simp [h.ne']
  ring

theorem floor_ratio {l : Filter ℕ} {v : ℕ → ℝ} (V : Tendsto v l atTop) :
    Tendsto (fun p => (1+log (⌊v p⌋₊:ℝ))/log (v p)) l (𝓝 1) := by
  have R := ((tendsto_nat_floor_div_atTop (R:=ℝ)).comp V).log one_ne_zero
  rw [log_one] at R
  have D := (((R.const_add 1).div_atTop (tendsto_log_atTop.comp V)).add_const (1:ℝ))
  rw [zero_add] at D
  apply D.congr'
  filter_upwards [V.eventually_gt_atTop 1,(tendsto_nat_floor_atTop.comp V).eventually_gt_atTop 0] with p vp fp
  change 0<⌊v p⌋₊ at fp
  have lp := (log_pos vp).ne'
  change (1+log ((⌊v p⌋₊:ℝ)/v p))/log (v p)+1=_
  rw [log_div (Nat.cast_ne_zero.mpr fp.ne') (zero_lt_one.trans vp).ne']
  field_simp [lp]
  ring

end Arxiv.«2501.03234».ThetaHardyRelativeCharge
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeCharge.original
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeCharge.floor_ratio
