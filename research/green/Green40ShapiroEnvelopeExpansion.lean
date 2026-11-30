import Green40CoveringRadiusEnvelope

/-! # Asymptotic expansion of Shapiro's explicit binary covering bound -/

open Filter Topology Real Green40CoveringRadiusEnvelope

namespace Green40ShapiroEnvelopeExpansion

private theorem inv_radius : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) := by
  simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ))

private theorem inv_log : Tendsto (fun r : ℝ => 1/log r) atTop (𝓝 0) :=
  inv_radius.comp tendsto_log_atTop

private theorem log_ratio : Tendsto (fun r : ℝ => log r/r) atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero

private theorem remainder_zero : Tendsto remainderTerm atTop (𝓝 0) := by
  have small : Tendsto (fun r : ℝ => 1/(r*log r)) atTop (𝓝 0) := by
    simpa only [one_div,mul_inv_rev,mul_zero] using inv_log.mul inv_radius
  have logone : Tendsto (fun r : ℝ => log (1+1/(r*log r))) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).add small
    simpa only [Function.comp_def,add_zero,log_one] using (continuousAt_log (x:=1) one_ne_zero).tendsto.comp
      (show Tendsto (fun r : ℝ => 1+1/(r*log r)) atTop (𝓝 1) by simpa using h)
  change Tendsto (fun r : ℝ => log (1+1/(r*log r))+2*log r/r) atTop (𝓝 0)
  simpa only [zero_add,mul_zero,mul_div_assoc] using logone.add (log_ratio.const_mul 2)

theorem multiplier_one : Tendsto multiplier atTop (𝓝 1) := by
  have e : Tendsto (fun r : ℝ => exp (1/log r)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,exp_zero] using (continuous_exp.tendsto (0:ℝ)).comp inv_log
  have d := (tendsto_const_nhds (x:=(1:ℝ))).sub (inv_radius.pow 2)
  have den : Tendsto (fun r : ℝ => 1-(1/r)^2) atTop (𝓝 1) := by simpa using d
  unfold multiplier
  simpa only [Pi.div_def,div_one] using e.div den one_ne_zero

theorem leading_ratio : Tendsto (fun r : ℝ => leading r/log r) atTop (𝓝 1) := by
  have q := (tendsto_const_nhds (x:=(1:ℝ))).add (log_ratio.comp tendsto_log_atTop)
  rw [add_zero] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have nz := (log_pos hr).ne'
  change 1+log (log r)/log r = (log r+log (log r))/log r
  field_simp

private theorem exponential_slope :
    Tendsto (fun r : ℝ => (exp (1/log r)-1)/(1/log r)) atTop (𝓝 1) := by
  have slope := (hasDerivAt_exp 0).tendsto_slope
  simp only [slope_fun_def_field,sub_zero,exp_zero] at slope
  refine slope.comp (tendsto_nhdsWithin_iff.mpr ⟨inv_log,?_⟩)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  exact (one_div_pos.mpr (log_pos hr)).ne'

private lemma correction_identity (l e v : ℝ) (h : 1-v ≠ 0) :
    ((e-1)*l+l*v)/(1-v)=l*(e/(1-v)-1) := by field_simp; ring

theorem multiplier_correction :
    Tendsto (fun r : ℝ => log r*(multiplier r-1)) atTop (𝓝 1) := by
  have small : Tendsto (fun r : ℝ => log r/r*(1/r)) atTop (𝓝 0) := by
    simpa using log_ratio.mul inv_radius
  have den : Tendsto (fun r : ℝ => 1-(1/r)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (inv_radius.pow 2)
  have q := (exponential_slope.add small).div den one_ne_zero
  rw [add_zero,div_one] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have rp := zero_lt_one.trans hr
  have lp := log_pos hr
  have hp : (1/r)^2<1 := pow_lt_one₀ (by positivity) ((div_lt_one rp).mpr hr) (by norm_num)
  change ((exp (1/log r)-1)/(1/log r)+log r/r*(1/r))/(1-(1/r)^2) = log r*(multiplier r-1)
  unfold multiplier
  calc
    _ = ((exp (1/log r)-1)*log r+log r*(1/r)^2)/(1-(1/r)^2) := by
      simp only [div_eq_mul_inv,one_mul,inv_inv]; ring
    _ = _ := correction_identity _ _ _ (sub_pos.mpr hp).ne'

theorem additive_expansion :
    Tendsto (fun r : ℝ => envelope r/r-(log r+log (log r))) atTop (𝓝 1) := by
  have h := (leading_ratio.mul multiplier_correction).add (remainder_zero.mul multiplier_one)
  rw [one_mul,zero_mul,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have rp := zero_lt_one.trans hr
  have lp := log_pos hr
  change leading r/log r*(log r*(multiplier r-1))+remainderTerm r*multiplier r = envelope r/r-leading r
  unfold envelope
  field_simp
  ring

theorem relative_expansion :
    Tendsto (fun r : ℝ => envelope r/(r*log r)) atTop (𝓝 1) := by
  have h := (additive_expansion.mul inv_log).add leading_ratio
  rw [mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have rp := zero_lt_one.trans hr
  have lp := log_pos hr
  change (envelope r/r-leading r)*(1/log r)+leading r/log r=_
  field_simp
  ring

#print axioms multiplier_correction
#print axioms additive_expansion
#print axioms relative_expansion

end Green40ShapiroEnvelopeExpansion
