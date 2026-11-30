import Green39DirectionScale

/-! # Rounded window lengths and Bernoulli densities bracketing the exact sample size -/

open Filter Topology Real Green39DirectionScale Green39CouponWindowScale

namespace Green39GapWindowScale

noncomputable def length (L : ℕ → ℝ) (k : ℕ) : ℕ := ⌊(k:ℝ)*L k⌋₊
noncomputable def density (z : ℝ) (k : ℕ) : ℝ := (1+z/(cutoff k:ℝ))/k

theorem adjustment (z : ℝ) : Tendsto (fun k : ℕ => 1+z/(cutoff k:ℝ)) atTop (𝓝 1) := by
  simpa only [add_zero,Function.comp_apply] using (tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_const_nhds.div_atTop (a:=z)
    (tendsto_natCast_atTop_atTop.comp top))

theorem density_top (z : ℝ) : Tendsto (density z) atTop (𝓝 0) :=
  (adjustment z).div_atTop tendsto_natCast_atTop_atTop

theorem rounding {L : ℕ → ℝ} (up : Tendsto L atTop atTop) :
    Tendsto (fun k : ℕ => (length L k:ℝ)/k-L k) atTop (𝓝 0) := by
  have lo := (tendsto_const_nhds.div_atTop (a:=(-1:ℝ)) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds _ _
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    have h := Nat.lt_floor_add_one ((k:ℝ)*L k)
    apply (le_sub_iff_add_le).mpr
    apply (le_div_iff₀ kp).mpr
    unfold length
    rw [add_mul,div_mul_cancel₀ _ kp.ne']
    linarith only [h]
  · filter_upwards [eventually_ge_atTop (1:ℕ),up.eventually_ge_atTop (0:ℝ)] with k hk nonneg
    have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
    apply sub_nonpos.mpr
    apply (div_le_iff₀ kp).mpr
    simpa [length,mul_comm] using Nat.floor_le (mul_nonneg kp.le nonneg)

theorem tilted {L : ℕ → ℝ} (up : Tendsto L atTop atTop)
    (scale : Tendsto (fun k : ℕ => L k/log k) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun k : ℕ => (length L k:ℝ)*density z k-L k) atTop (𝓝 0) := by
  have sm := scale.mul log_small
  simp only [mul_zero] at sm
  have lsm : Tendsto (fun k : ℕ => L k/(cutoff k:ℝ)) atTop (𝓝 0) := by
    apply sm.congr'
    filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k pos;field_simp
  have h := ((rounding up).mul (adjustment z)).add (lsm.const_mul z)
  simp only [zero_mul,mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards with k
  dsimp [density];ring

theorem log_damping {L : ℕ → ℝ} (up : Tendsto L atTop atTop)
    (scale : Tendsto (fun k : ℕ => L k/log k) atTop (𝓝 1)) (z : ℝ) :
    Tendsto (fun k : ℕ => (length L k:ℝ)*log (1-density z k)+L k) atTop (𝓝 0) := by
  let s := density z
  let m := length L
  have dtop := density_top z
  have ll := scale.mul (log_loss 1)
  simp only [pow_one,mul_zero] at ll
  have lk : Tendsto (fun k : ℕ => L k/k) atTop (𝓝 0) := by
    apply ll.congr'
    filter_upwards [log_top.eventually_gt_atTop (0:ℝ)] with k lg;field_simp
  have loss := lk.mul (adjustment z)
  have ls : Tendsto (fun k : ℕ => L k*s k) atTop (𝓝 0) := by
    simpa only [zero_mul] using loss.congr (fun k => by dsimp [s,density];ring)
  have near := tilted up scale z
  have err := (near.mul dtop).add ls
  simp only [zero_mul,add_zero] at err
  have tiny : Tendsto (fun k : ℕ => (m k:ℝ)*(s k)^2) atTop (𝓝 0) := by
    apply err.congr;intro k;change (_-L k)*s k+L k*s k=_;ring
  have lo := (near.neg).sub (tiny.const_mul 2)
  simp only [neg_zero,mul_zero,sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo (by simpa only [neg_zero] using near.neg) _ _
  all_goals
    filter_upwards [dtop.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with k bound
    change s k<1/2 at bound
    have pos : 0<1-s k := by linarith only [bound]
    have lg := log_le_sub_one_of_pos pos
  · have low := one_sub_inv_le_log_of_pos pos
    have corr : -s k-2*(s k)^2≤1-(1-s k)⁻¹ := by
      apply (le_sub_iff_add_le).mpr
      have := mul_le_mul_of_nonneg_left (le_of_lt bound) (sq_nonneg (s k))
      apply le_of_mul_le_mul_right _ pos
      rw [add_mul,inv_mul_cancel₀ pos.ne']
      nlinarith only [this]
    have x := mul_le_mul_of_nonneg_left (corr.trans low) (Nat.cast_nonneg (m k))
    change -((m k:ℝ)*s k-L k)-2*((m k:ℝ)*(s k)^2)≤_
    linarith only [x]
  · have x := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (m k))
    change (m k:ℝ)*log (1-s k)+L k ≤ -((m k:ℝ)*s k-L k)
    linarith only [x]

#print axioms tilted
#print axioms log_damping

end Green39GapWindowScale
