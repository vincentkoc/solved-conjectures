import Green39PrimeDirectionTails

/-! # The fraction of progression directions that cover a uniform square-root sample -/

open Filter Topology Real Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39ProgressionBudgetRegimes

namespace Green39ProgressionSlopeLimit

theorem fixed_centre (c z : ℝ) : Tendsto (centre 0 c z) atTop (𝓝 (exp (-exp (-c)))) := by
  exact Real.continuous_exp.continuousAt.tendsto.comp (fixed c z).neg

theorem remainder {d : Prime → ℝ} {v : ℝ} (gap : Tendsto d atTop (𝓝 v)) (nz : v≠0) :
    Tendsto (fun p => 166/((J p:ℝ)^2*(d p)^2)+16/(J p:ℝ)^6) atTop (𝓝 0) := by
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  have h := (((inv.pow 2).const_mul 166).div (gap.pow 2) (pow_ne_zero 2 nz)).add ((inv.pow 6).const_mul 16)
  simp only [zero_pow (by decide : 2≠0),zero_pow (by decide : 6≠0),mul_zero,zero_div,add_zero] at h
  apply h.congr
  intro p
  change 166*(1/(J p:ℝ))^2/(d p)^2+16*(1/(J p:ℝ))^6=_
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,inv_pow];ring

theorem complement_limit {f : Prime → ℝ} (lim : Tendsto (fun p => 1-f p) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [sub_zero,sub_sub_cancel,Pi.sub_apply] using (tendsto_const_nhds (x:=(1:ℝ))).sub lim

theorem below_limit (c a : ℝ) (lt : a<exp (-exp (-c))) :
    Tendsto (selected 0 c (fun _ => a)) atTop (𝓝 1) := by
  have g := fixed_centre c (-1)
  have small := lower_tail (by norm_num : (0:ℝ)≤1) c (fun _ => a) (g.eventually_const_lt lt)
  apply complement_limit
  exact squeeze_zero' (Eventually.of_forall (fun p => sub_nonneg.mpr (unit 0 c _ p).2)) small
    (remainder (g.sub_const a) (sub_pos.mpr lt).ne')

theorem above_limit (c a : ℝ) (lt : exp (-exp (-c))<a) :
    Tendsto (selected 0 c (fun _ => a)) atTop (𝓝 0) := by
  have g := fixed_centre c 1
  have small := upper_tail (by norm_num : (0:ℝ)≤1) c (fun _ => a) (g.eventually_lt_const lt)
  exact squeeze_zero' (Eventually.of_forall (fun p => (unit 0 c _ p).1)) small
    (remainder (tendsto_const_nhds.sub g) (sub_pos.mpr lt).ne')

#print axioms below_limit
#print axioms above_limit

end Green39ProgressionSlopeLimit
