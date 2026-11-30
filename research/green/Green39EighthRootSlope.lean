import Green39ProgressionBudgetRegimes

/-! # The logarithmic slope of the integer cutoff -/

open Filter Topology Real Green39DirectionScale Green39PrimeAffineThreshold
open Green39PrimeGapIntensity Green39CouponWindowScale

namespace Green39EighthRootSlope

theorem log_ratio : Tendsto (fun p : Prime => log (K p)/log (J p)) atTop (𝓝 8) := by
  have grow := log_top.comp cutoff_top
  have small := tendsto_const_nhds.div_atTop (a:=8*log 2) grow
  have hi := (tendsto_const_nhds (x:=(8:ℝ))).add small
  simp only [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  all_goals
    filter_upwards [cutoff_top.eventually_ge_atTop (2:ℕ)] with p two
    have jp : (0:ℝ)<J p := by exact_mod_cast (show 0<J p by omega)
    have lp : 0<log (J p) := log_pos (by exact_mod_cast (show 1<J p by omega))
    obtain ⟨low,up⟩ := bounds (K p)
    change (J p)^8≤K p at low
    change K p<(J p+1)^8 at up
  · apply (le_div_iff₀ lp).mpr
    have h := log_le_log (pow_pos jp 8) (show (J p:ℝ)^8≤K p by exact_mod_cast low)
    simpa using h
  · apply (div_le_iff₀ lp).mpr
    have kp : 0<K p := (Nat.pow_pos (by omega : 0<J p)).trans_le low
    have up' := up.le.trans (Nat.pow_le_pow_left (by omega : J p+1≤2*J p) 8)
    have h := log_le_log (by exact_mod_cast kp : (0:ℝ)<K p)
      (show (K p:ℝ)≤(2*(J p:ℝ))^8 by exact_mod_cast up')
    rw [log_pow,log_mul (by norm_num) jp.ne'] at h
    change log (K p)≤(8+8*log 2/log (J p))*log (J p)
    rw [add_mul,div_mul_cancel₀ _ lp.ne'];push_cast at h;linarith

theorem decay {r : Prime → ℝ} {a : ℝ} (slope : Tendsto (fun p => r p/log (J p)) atTop (𝓝 a))
    (lt : a<1) : Tendsto (fun p => exp (2*r p)/(J p:ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨b,ab,bo⟩ := exists_between lt
  have upper := slope.eventually_lt_const ab
  have neg := (tendsto_rpow_neg_atTop (by linarith : 0<2*(1-b))).comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  apply squeeze_zero' _ _ neg
  · exact Eventually.of_forall (fun p => div_nonneg (exp_pos _).le (sq_nonneg _))
  · filter_upwards [upper,cutoff_top.eventually_ge_atTop (2:ℕ)] with p h two
    have jp : (0:ℝ)<J p := by exact_mod_cast (show 0<J p by omega)
    have lp : 0<log (J p) := log_pos (by exact_mod_cast (show 1<J p by omega))
    have rb := (div_lt_iff₀ lp).mp h
    change exp (2*r p)/(J p:ℝ)^2≤(J p:ℝ)^(-(2*(1-b)))
    rw [← rpow_natCast (J p:ℝ) 2,rpow_def_of_pos jp,rpow_def_of_pos jp,←exp_sub]
    apply exp_le_exp.mpr
    push_cast; nlinarith only [rb]

#print axioms log_ratio
#print axioms decay

end Green39EighthRootSlope
