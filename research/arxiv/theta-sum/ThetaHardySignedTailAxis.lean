import ThetaHardySignedTailMesh
import ThetaMultipleHarmonicError
import ThetaHardyHeightScale

/-! The unit-denominator axis supplies one quarter of log p at every fixed square-root cutoff. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailAxis
open ThetaHardySignedTailMesh ThetaHardyFullCharge ThetaDivisibleDiagonal ThetaHardyHeightScale
open ThetaHardySquareRootCutoff (root)

lemma index (H : ℕ) : axisWeight H=oddHarmonic ((H+1)/2) := by
  induction H with
  | zero => simp [axisWeight,axis,oddHarmonic]
  | succ H ih =>
    change (∑ i∈range (H+1),if (i+1)%2=1 then ((i+1:ℕ):ℝ)⁻¹ else 0)=_
    rw [sum_range_succ]
    change axisWeight H+_=_
    rw [ih]
    by_cases par : (H+1)%2=1
    · rw [if_pos par,show (H+1+1)/2=(H+1)/2+1 by omega]
      simp only [oddHarmonic,sum_range_succ]
      congr 2
      exact_mod_cast (show H+1=2*((H+1)/2)+1 by omega)
    · rw [if_neg par,add_zero,show (H+1+1)/2=(H+1)/2 by omega]

theorem centered {ι : Type*} {l : Filter ι} {p : ι → ℕ} (P : Tendsto p l atTop) {t : ℝ} (ht : 0<t) :
    Tendsto (fun i => axisWeight (cap (p i) t)-log (p i:ℝ)/4) l
      (𝓝 ((eulerMascheroniConstant+log 2+log (1/t))/2)) := by
  let H i := cap (p i) t
  obtain ⟨G,r,_⟩ := caps P ht 1
  obtain ⟨ratio,_,_,_⟩ := ThetaHardyBoundaryScales.products P r
  have loglim := ratio.log (by positivity : (1/t)≠0)
  have zero := (tendsto_const_nhds (x:=(3:ℝ))).div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp G)
  let R i := axisWeight (H i)-(log ((H i+1:ℕ):ℝ)+eulerMascheroniConstant+log 2)/2
  have small : Tendsto R l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ zero
    filter_upwards [G.eventually_gt_atTop 1] with i hi
    have e := ThetaMultipleHarmonicError.row (u:=1) (p:=H i+1) (by decide) hi
    change |axisWeight (H i)-_|≤3/((H i+1:ℕ):ℝ)
    rw [index]
    simpa only [multiplierCount,Nat.add_sub_cancel,Nat.div_one,Nat.cast_one,log_one,sub_zero,mul_one] using e
  have L := small.add (((loglim.const_add (eulerMascheroniConstant+log 2))).div_const 2)
  rw [zero_add] at L
  apply L.congr'
  filter_upwards [P.eventually_gt_atTop 0] with i pi
  change R i+(eulerMascheroniConstant+log 2+log (((H i+1:ℕ):ℝ)/√(p i:ℝ)))/2=_
  rw [log_div (by positivity) (sqrt_pos.mpr (Nat.cast_pos.mpr pi)).ne',log_sqrt (Nat.cast_nonneg _)]
  unfold R
  ring

theorem original {ι : Type*} {l : Filter ι} {p : ι → ℕ} (P : Tendsto p l atTop) {t : ℝ} (ht : 0<t) :
    Tendsto (fun i => axisWeight (cap (p i) t)/log (p i:ℝ)) l (𝓝 (1/4)) := by
  have L := (centered P ht).div_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P))
  have v := L.add_const (1/4:ℝ)
  rw [zero_add] at v
  apply v.congr'
  filter_upwards [P.eventually_gt_atTop 1] with i pi
  have lp := log_pos (show (1:ℝ)<p i by exact_mod_cast pi)
  simp only [Function.comp_apply]
  field_simp [lp.ne']
  ring

end Arxiv.«2501.03234».ThetaHardySignedTailAxis
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailAxis.centered
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailAxis.original
