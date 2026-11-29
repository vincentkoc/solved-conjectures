import ThetaHardySignedTailAxis

/-! The signed unit-denominator contribution at an arbitrary increasing hyperbola cutoff. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightAxis
open ThetaHardySignedTailMesh ThetaDivisibleDiagonal

theorem centered : Tendsto (fun H : ℕ => axisWeight H-log (H:ℝ)/2) atTop
    (𝓝 ((eulerMascheroniConstant+log 2)/2)) := by
  let c := (eulerMascheroniConstant+log 2)/2
  let R (H : ℕ) := axisWeight H-(log ((H+1:ℕ):ℝ)+eulerMascheroniConstant+log 2)/2
  have G : Tendsto (fun H : ℕ => H+1) atTop atTop := tendsto_add_atTop_nat 1
  have T := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp G
  have small : Tendsto R atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ((tendsto_const_nhds (x:=(3:ℝ))).div_atTop T)
    filter_upwards [eventually_gt_atTop 0] with H h
    have e := ThetaMultipleHarmonicError.row (u:=1) (p:=H+1) (by decide) (by omega)
    change |axisWeight H-_|≤3/((H+1:ℕ):ℝ)
    rw [ThetaHardySignedTailAxis.index]
    simpa only [multiplierCount,Nat.add_sub_cancel,Nat.div_one,Nat.cast_one,log_one,sub_zero,mul_one] using e
  have z := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 1
  rw [add_zero] at z
  have L := ((z.log one_ne_zero).div_const 2).add small
  rw [log_one,zero_div,zero_add] at L
  have v := L.add_const c
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with H h
  have hp : (0:ℝ)<H := Nat.cast_pos.mpr h
  change log (1+1/(H:ℝ))/2+R H+c=_
  rw [show 1+1/(H:ℝ)=((H+1:ℕ):ℝ)/H by push_cast;field_simp,log_div (by positivity) hp.ne']
  dsimp [R,c]
  ring

end Arxiv.«2501.03234».ThetaHardyPowerHeightAxis
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightAxis.centered
