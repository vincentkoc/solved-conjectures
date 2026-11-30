import ThetaHardyConductorProjection
import ThetaLCMPredictionLimit

/-! The full conductor tail above H floor(sqrt H) is negligible at the optimal lcm prediction scale. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaPairwiseRiskScale
open ThetaHardyConductorProjection (omitted)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaLCMPredictionLimit (scale)

lemma log_ratio : Tendsto (fun h : ℕ => log h/(h.sqrt:ℝ)) atTop (𝓝 0) := by
  have base := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul 2
  rw [mul_zero] at base
  apply squeeze_zero' _ _ base
  · filter_upwards [eventually_ge_atTop 1] with n lo
    exact div_nonneg (log_nonneg (by exact_mod_cast lo)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with n lo
    have sl : 1≤n.sqrt := Nat.sqrt_pos.mpr lo
    have sp : 0<(n.sqrt:ℝ) := Nat.cast_pos.mpr sl
    have rp : 0< sqrt (n:ℝ) := sqrt_pos_of_pos (Nat.cast_pos.mpr lo)
    have approx := real_sqrt_lt_nat_sqrt_succ (a:=n)
    have up : sqrt (n:ℝ)≤2*(n.sqrt:ℝ) := by
      linarith only [approx,show (1:ℝ)≤(n.sqrt:ℝ) by exact_mod_cast sl]
    change log n/(n.sqrt:ℝ)≤2*(log n/(n:ℝ)^(1/2:ℝ))
    rw [←sqrt_eq_rpow,←mul_div_assoc,div_le_div_iff₀ sp rp]
    nlinarith only [mul_le_mul_of_nonneg_left up (log_nonneg (show 1≤(n:ℝ) by exact_mod_cast lo))]

theorem negligible (hAP : ProgressionMangoldt) :
    Tendsto (fun h : ℕ => scale h*omitted (h*h.sqrt)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => n*n.sqrt) atTop atTop := tendsto_atTop_mono' atTop
    (by filter_upwards [eventually_ge_atTop 1] with n lo;exact Nat.le_mul_of_pos_right n (Nat.sqrt_pos.mpr lo)) tendsto_id
  have tail := (ThetaFullConductorTailConstant.decay (ThetaSpectralVariance.original_variance hAP).1).comp grow
  have lim := log_ratio.mul tail
  rw [zero_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n lo
  have pos : (n.sqrt:ℝ)≠0 := (Nat.cast_pos.mpr (Nat.sqrt_pos.mpr lo)).ne'
  change (log n/(n.sqrt:ℝ))*((↑(n*n.sqrt):ℝ)*omitted (n*n.sqrt))=scale n*omitted (n*n.sqrt)
  rw [Nat.cast_mul]
  unfold scale
  field_simp

end Arxiv.«2501.03234».ThetaPairwiseRiskScale
#print axioms Arxiv.«2501.03234».ThetaPairwiseRiskScale.negligible
