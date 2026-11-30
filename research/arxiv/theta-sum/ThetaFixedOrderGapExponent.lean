import ThetaFixedOrderGapHierarchy
import ThetaFloorRootLogScale

/-! The exact power exponent of the error still discarded at any fixed positive interaction order. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFixedOrderGapExponent
open ThetaFixedOrderGapHierarchy (gap)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)
open ThetaConductorModelMean (coefficient)
open ThetaThreePrimeInteractionGap (sqrt_grows)

lemma root_scale (hAP : ProgressionMangoldt) {r : ℕ} (rp : 0<r) :
    Tendsto (fun H : ℕ => log (gap r H)/log (H.sqrt:ℝ)) atTop (𝓝 (-(↑(r+1:ℕ):ℝ))) := by
  obtain ⟨c,cp,lower⟩ := ThetaFixedOrderInteractionGap.lower hAP r
  let k : ℝ := (r+1:ℕ)
  let C := max 1 (coefficient+1)
  have Cp : 0<C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have upper := ThetaFixedOrderInteractionGap.upper hAP rp (show coefficient<C from
    (lt_add_one _).trans_le (le_max_right _ _))
  have ll := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ThetaFloorRootLogScale.grows).const_mul k
  have A := ((ThetaFloorRootLogScale.constant (log c)).sub ll).sub_const k
  have B := (ThetaFloorRootLogScale.constant (log C)).sub_const k
  rw [mul_zero,sub_zero,zero_sub] at A
  rw [zero_sub] at B
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' A B
  all_goals filter_upwards [sqrt_grows.eventually (eventually_ge_atTop 2),lower,upper] with H hh lo hi
  all_goals let x : ℝ := H.sqrt
  all_goals have xp : 0<x := Nat.cast_pos.mpr (by omega)
  all_goals have lp : 0<log x := log_pos (Nat.one_lt_cast.mpr hh)
  all_goals change c<(x*log x)^(r+1)*gap r H at lo
  all_goals change x^(r+1)*gap r H<C at hi
  all_goals have gp : 0<gap r H := pos_of_mul_pos_right (cp.trans lo) (pow_nonneg (mul_pos xp lp).le _)
  · have l := (log_lt_log cp lo).le
    rw [log_mul (pow_ne_zero _ (mul_pos xp lp).ne') gp.ne',log_pow,log_mul xp.ne' lp.ne'] at l
    change log c/log x-k*(log (log x)/log x)-k≤log (gap r H)/log x
    apply (le_div_iff₀ lp).mpr
    field_simp [lp.ne']
    change log c≤k*(log x+log (log x))+log (gap r H) at l
    linarith
  · have l := (log_lt_log (mul_pos (pow_pos xp _) gp) hi).le
    rw [log_mul (pow_ne_zero _ xp.ne') gp.ne',log_pow] at l
    change log (gap r H)/log x≤log C/log x-k
    apply (div_le_iff₀ lp).mpr
    rw [sub_mul,div_mul_cancel₀ _ lp.ne']
    change k*log x+log (gap r H)≤log C at l
    linarith

theorem original (hAP : ProgressionMangoldt) {r : ℕ} (rp : 0<r) :
    Tendsto (fun H : ℕ => log (gap r H)/log (H:ℝ)) atTop (𝓝 (-(↑(r+1:ℕ):ℝ)/2)) := by
  apply ((root_scale hAP rp).div ThetaFloorRootLogScale.original (by norm_num)).congr'
  filter_upwards [sqrt_grows.eventually (eventually_ge_atTop 2)] with H hh
  have l := log_pos (Nat.one_lt_cast.mpr hh : 1<(H.sqrt:ℝ))
  change (log (gap r H)/log (H.sqrt:ℝ))/(log (H:ℝ)/log (H.sqrt:ℝ))=log (gap r H)/log (H:ℝ)
  field_simp [l.ne']

end Arxiv.«2501.03234».ThetaFixedOrderGapExponent
#print axioms Arxiv.«2501.03234».ThetaFixedOrderGapExponent.original
