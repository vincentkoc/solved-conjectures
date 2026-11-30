import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

/-! # The finite permutation probability and its Stirling normalization -/

open scoped Pointwise

open Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical

noncomputable def hit_rate (b : ℕ) : ℝ := (b.factorial:ℝ)/(b:ℝ)^b

theorem hit_positive {b : ℕ} (bp : 0<b) : 0<hit_rate b := by unfold hit_rate;positivity

theorem hit_le_one {b : ℕ} (bp : 0<b) : hit_rate b≤1 := by
  unfold hit_rate
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast Nat.factorial_le_pow b

theorem hit_stirling {b : ℕ} (bp : 0<b) :
    hit_rate b=Stirling.stirlingSeq b*sqrt (2*b)*exp (-(b:ℝ)) := by
  have ne : (b:ℝ)≠0 := by positivity
  have sq : sqrt (2*(b:ℝ))≠0 := by positivity
  rw [show -(b:ℝ)=(b:ℝ)*(-1) by ring,exp_nat_mul,exp_neg]
  unfold hit_rate Stirling.stirlingSeq
  rw [div_pow,inv_pow]
  field_simp

theorem logarithmic_rate : Tendsto (fun b : ℕ => log (hit_rate b)/(b:ℝ)) atTop (𝓝 (-1)) := by
  have grow := tendsto_natCast_atTop_atTop (R:=ℝ)
  have st := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).div_atTop grow
  have ln : Tendsto (fun b : ℕ => log (b:ℝ)/(b:ℝ)) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp grow
  have c := (tendsto_const_nhds (x:=log 2)).div_atTop grow
  have lim := ((st.add ((c.add ln).div_const 2)).sub (tendsto_const_nhds (x:=(1:ℝ))))
  simp only [zero_add,zero_div,zero_sub] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b bp
  have bn : (b:ℝ)≠0 := by positivity
  have sn : 0<Stirling.stirlingSeq b := by unfold Stirling.stirlingSeq;positivity
  rw [hit_stirling bp,log_mul (by positivity) (by positivity),log_mul sn.ne' (by positivity),
    log_sqrt (by positivity),log_mul (by norm_num) bn,log_exp]
  field_simp <;> ring

theorem hit_vanishes : Tendsto hit_rate atTop (𝓝 0) := by
  have grow : Tendsto (fun b : ℕ => (b:ℝ)*(1/2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by norm_num)
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with b hb using (hit_positive hb).le
  filter_upwards [eventually_gt_atTop (0:ℕ),logarithmic_rate.eventually_lt_const (by norm_num : (-1:ℝ)< -(1/2))] with b hb hl
  apply le_of_lt
  change hit_rate b<exp (-((b:ℝ)*(1/2)))
  rw [←Real.log_lt_iff_lt_exp (hit_positive hb)]
  have h := (div_lt_iff₀ (by positivity : (0:ℝ)<b)).mp hl
  linarith

theorem prefactor : Tendsto (fun b : ℕ => hit_rate b*exp b/sqrt (2*b*π)) atTop (𝓝 1) := by
  have sp : sqrt π≠0 := by positivity
  have lim := Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (sqrt π)
  rw [div_self sp] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with b bp
  have sq : sqrt (2*(b:ℝ))≠0 := by positivity
  rw [hit_stirling bp,exp_neg,sqrt_mul (by positivity : (0:ℝ)≤2*b)]
  field_simp

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.hit_rate
#print axioms Green51ExactTilingMenus.hit_positive
#print axioms Green51ExactTilingMenus.hit_le_one
#print axioms Green51ExactTilingMenus.hit_stirling
#print axioms Green51ExactTilingMenus.logarithmic_rate
#print axioms Green51ExactTilingMenus.hit_vanishes
#print axioms Green51ExactTilingMenus.prefactor
