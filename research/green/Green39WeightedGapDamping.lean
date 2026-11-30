import Green39GapWindowScale

/-! # Rounding and log damping at the extra logarithmic precision needed for a direction catalogue -/

open Real Filter Topology Green39GapWindowScale Green39DirectionScale Green39CouponWindowScale

namespace Green39WeightedGapDamping

theorem squared_log_cutoff :
    Tendsto (fun k : ℕ => (log k)^2/(cutoff k:ℝ)) atTop (𝓝 0) := by
  have upper := ((log_loss 2).comp top).const_mul 256
  simp only [mul_zero] at upper
  apply squeeze_zero' (Eventually.of_forall fun k => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) _ upper
  filter_upwards [top.eventually_ge_atTop (2:ℕ),eventually_ge_atTop (1:ℕ)] with k two one
  have sq := pow_le_pow_left₀ (log_nonneg (by exact_mod_cast one)) (log_bound two) 2
  apply (div_le_div_of_nonneg_right sq (Nat.cast_nonneg (α:=ℝ) (cutoff k))).trans_eq
  dsimp;ring

theorem rounding {L : ℕ → ℝ} (up : Tendsto L atTop atTop) :
    Tendsto (fun k : ℕ => log k*((length L k:ℝ)/k-L k)) atTop (𝓝 0) := by
  have lo := (log_loss 1).neg
  simp only [pow_one,neg_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds
  all_goals
    filter_upwards [eventually_ge_atTop (1:ℕ),up.eventually_ge_atTop (0:ℝ)] with k hk nonneg
    have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have lg : 0≤log (k:ℝ) := log_nonneg (by exact_mod_cast hk)
  · have lb : -(1/(k:ℝ))≤(length L k:ℝ)/k-L k := by
      apply (le_sub_iff_add_le).mpr
      apply (le_div_iff₀ kp).mpr
      have h := Nat.lt_floor_add_one ((k:ℝ)*L k)
      unfold length
      field_simp
      linarith only [h]
    exact (show -(log (k:ℝ)/k)=log k*(-(1/(k:ℝ))) by ring).le.trans (mul_le_mul_of_nonneg_left lb lg)
  · have ub := (div_le_iff₀ kp).mpr (show (length L k:ℝ)≤L k*k by
      simpa [length,mul_comm] using Nat.floor_le (mul_nonneg kp.le nonneg))
    exact mul_nonpos_of_nonneg_of_nonpos lg (sub_nonpos.mpr ub)

theorem tilted {L : ℕ → ℝ} (up : Tendsto L atTop atTop)
    (scale : Tendsto (fun k : ℕ => L k/log k) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun k : ℕ => log k*((length L k:ℝ)*density z k-L k)) atTop (𝓝 0) := by
  have small := scale.mul squared_log_cutoff
  simp only [mul_zero] at small
  have v : Tendsto (fun k : ℕ => log k*L k/(cutoff k:ℝ)) atTop (𝓝 0) := by
    apply small.congr'
    filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k pos;field_simp
  have h := ((rounding up).mul (adjustment z)).add (v.const_mul z)
  simp only [zero_mul,mul_zero,add_zero] at h
  apply h.congr;intro k;dsimp [density];ring

theorem damping {L : ℕ → ℝ} (up : Tendsto L atTop atTop)
    (scale : Tendsto (fun k : ℕ => L k/log k) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun k : ℕ => log k*((length L k:ℝ)*log (1-density z k)+L k)) atTop (𝓝 0) := by
  let s := density z
  let m := length L
  have near := tilted up scale z
  have prod := (scale.mul (log_loss 2)).mul (adjustment z)
  simp only [mul_zero,zero_mul] at prod
  have ls : Tendsto (fun k : ℕ => log k*L k*s k) atTop (𝓝 0) := by
    apply prod.congr'
    filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k pos
    dsimp [s,density];field_simp
  have err := (near.mul (density_top z)).add ls
  simp only [zero_mul,add_zero] at err
  have tiny : Tendsto (fun k : ℕ => log k*((m k:ℝ)*(s k)^2)) atTop (𝓝 0) := by
    apply err.congr;intro k;change log k*((m k:ℝ)*s k-L k)*s k+log k*L k*s k=_;ring
  have lo := near.neg.sub (tiny.const_mul 2)
  simp only [neg_zero,mul_zero,sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (by simpa only [neg_zero] using near.neg) _ _
  all_goals
    filter_upwards [(density_top z).eventually_lt_const (by norm_num : (0:ℝ)<1/2),
      eventually_ge_atTop (1:ℕ)] with k bound one
    change s k<1/2 at bound
    have pos : 0<1-s k := by linarith only [bound]
    have lg : 0≤log (k:ℝ) := log_nonneg (by exact_mod_cast one)
  · have corr : -s k-2*(s k)^2≤1-(1-s k)⁻¹ := by
      apply (le_sub_iff_add_le).mpr
      have := mul_le_mul_of_nonneg_left bound.le (sq_nonneg (s k))
      apply le_of_mul_le_mul_right _ pos
      rw [add_mul,inv_mul_cancel₀ pos.ne'];nlinarith only [this]
    have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (corr.trans (one_sub_inv_le_log_of_pos pos)) (Nat.cast_nonneg (m k))) lg
    change -(log k*((m k:ℝ)*s k-L k))-2*(log k*((m k:ℝ)*(s k)^2))≤log k*((m k:ℝ)*log (1-s k)+L k)
    nlinarith only [b]
  · have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos pos) (Nat.cast_nonneg (m k))) lg
    change log k*((m k:ℝ)*log (1-s k)+L k)≤ -(log k*((m k:ℝ)*s k-L k))
    nlinarith only [b]

#print axioms squared_log_cutoff
#print axioms damping

end Green39WeightedGapDamping
