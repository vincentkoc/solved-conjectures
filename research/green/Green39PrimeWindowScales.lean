import Green39CouponWindowScale

/-! # The finite population correction at a prime critical order -/

open Real Filter Topology Green39CouponWindowScale

namespace Green39PrimeWindowScales

noncomputable def level (c : ℝ) (k : ℕ) : ℝ := log k+c

noncomputable def depletion (c : ℝ) (k : ℕ) : ℝ := (1+level c k)/k

noncomputable def correction (c : ℝ) (k : ℕ) : ℝ :=
  level c k * depletion c k / (1-depletion c k)

theorem depleted (c : ℝ) : Tendsto (depletion c) atTop (𝓝 0) := by
  have v := tendsto_const_nhds.div_atTop (a := 1+c) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (log_loss 1).add v
  simp only [add_zero, pow_one] at h
  apply h.congr; intro k; unfold depletion level; ring

theorem corrected (c : ℝ) : Tendsto (correction c) atTop (𝓝 0) := by
  have v := tendsto_const_nhds.div_atTop (a := c*(1+c)) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lin := (log_loss 1).const_mul (1+2*c)
  have h := ((log_loss 2).add lin).add v
  have eq : Tendsto (fun k => level c k*depletion c k) atTop (𝓝 0) := by
    simp only [mul_zero, add_zero] at h
    apply h.congr
    intro k;unfold depletion;unfold level
    simp only [pow_one];ring
  change Tendsto (fun k => level c k*depletion c k/(1-depletion c k)) atTop (𝓝 0)
  simpa only [Pi.div_def, sub_zero, zero_div] using eq.div (tendsto_const_nhds.sub (depleted c)) (by norm_num : 1-(0:ℝ)≠0)

theorem exp_loss (c : ℝ) :
    Tendsto (fun k => exp (-c-correction c k)) atTop (𝓝 (exp (-c))) := by
  apply Real.continuous_exp.continuousAt.tendsto.comp
  simpa only [sub_zero] using (tendsto_const_nhds (x := -c) |>.sub (corrected c))

theorem scale_limit :
    Tendsto (fun k : ℕ => (1+2*((k:ℝ)+1))/k) atTop (𝓝 2) := by
  have v := tendsto_const_nhds.div_atTop (a:=(3:ℝ)) tendsto_natCast_atTop_atTop
  apply (show Tendsto (fun k : ℕ => 2+3/(k:ℝ)) atTop (𝓝 2) by
    simpa only [add_zero] using (tendsto_const_nhds (x:=(2:ℝ))).add v).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  field_simp;ring

#print axioms corrected
#print axioms exp_loss

end Green39PrimeWindowScales
