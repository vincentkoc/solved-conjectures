import Mathlib

/-! # Real scales for the second-order translate-cover window -/

open Real Filter Topology

namespace Green39CouponWindowScale

noncomputable def level (c : ℝ) (k : ℕ) : ℝ := log k-log (log k)+c

noncomputable def shift (k : ℕ) : ℝ := (k:ℝ)/(log k)^2

theorem log_top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_loss (j : ℕ) : Tendsto (fun k : ℕ => (log (k:ℝ))^j/k) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => (log t)^j/t) atTop (𝓝 0) := by
    simpa only [rpow_one,rpow_natCast] using (isLittleO_log_rpow_rpow_atTop (j:ℝ) (s:=1) zero_lt_one).tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

theorem level_ratio (c : ℝ) : Tendsto (fun k => level c k/log k) atTop (𝓝 1) := by
  have low := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_top
  have small := tendsto_const_nhds.div_atTop (a:=c) log_top
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub low |>.add small
  simp only [sub_zero,add_zero] at h
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k pos
  simp only [Function.comp_apply,id_eq]
  dsimp [level]
  field_simp

theorem ratio_of_error (c : ℝ) {a : ℕ → ℝ}
    (error : Tendsto (fun k => a k-level c k) atTop (𝓝 0)) :
    Tendsto (fun k => a k/log k) atTop (𝓝 1) := by
  have e := error.div_atTop log_top
  have h := (level_ratio c).add e
  simpa only [add_zero,←add_div,add_sub_cancel] using h

theorem level_top (c : ℝ) : Tendsto (level c) atTop atTop := by
  have h := (level_ratio c).pos_mul_atTop zero_lt_one log_top
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k p
  exact div_mul_cancel₀ _ p.ne'

theorem gap {c : ℝ} {a : ℕ → ℝ} (error : Tendsto (fun k => a k-level c k) atTop (𝓝 0)) :
    Tendsto (fun k => a k-log ((k:ℝ)/a k)) atTop (𝓝 c) := by
  have ratio := ratio_of_error c error
  have logs := (Real.continuousAt_log one_ne_zero).tendsto.comp ratio
  have h := (error.add logs).add_const c
  simp only [log_one,add_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),log_top.eventually_gt_atTop (0:ℝ),ratio.eventually (lt_mem_nhds zero_lt_one)] with k hk z quot
  have pos : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have ap : 0<a k := (div_pos_iff_of_pos_right z).mp quot
  change (a k-level c k)+log (a k/log k)+c = _
  rw [log_div ap.ne' z.ne',log_div pos.ne' ap.ne']
  unfold level
  ring

theorem small_shift {c : ℝ} {a : ℕ → ℝ} (error : Tendsto (fun k => a k-level c k) atTop (𝓝 0)) :
    Tendsto (fun k => a k/(log k)^2) atTop (𝓝 0) := by
  simpa only [div_div,pow_two] using (ratio_of_error c error).div_atTop log_top

theorem linear_loss {c : ℝ} {a : ℕ → ℝ} (error : Tendsto (fun k => a k-level c k) atTop (𝓝 0)) :
    Tendsto (fun k => a k/k) atTop (𝓝 0) := by
  have h := (ratio_of_error c error).mul (log_loss 1)
  simp only [mul_zero,pow_one] at h
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k hz
  field_simp

theorem square_loss {c : ℝ} {a : ℕ → ℝ} (error : Tendsto (fun k => a k-level c k) atTop (𝓝 0)) :
    Tendsto (fun k => (a k)^2/k) atTop (𝓝 0) := by
  have h := ((ratio_of_error c error).pow 2).mul (log_loss 2)
  simp only [mul_zero] at h
  apply h.congr'
  filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k hz
  field_simp

#print axioms level_ratio
#print axioms gap
#print axioms small_shift
#print axioms square_loss

end Green39CouponWindowScale
