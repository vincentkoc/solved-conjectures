import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Independent trials for a vanishing single-coordinate probability -/

open scoped Pointwise

open Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical

theorem rare_log_bounds {x : ℝ} (hx : x<1) : -x/(1-x)≤log (1-x) ∧ log (1-x)≤ -x := by
  have p : 0<1-x := by linarith
  have low := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv,show (1-x)⁻¹-1=x/(1-x) by field_simp;ring] at low
  have hi := log_le_sub_one_of_pos p
  rw [neg_div]
  constructor <;> linarith

theorem bounded_trials (x : ℕ → ℝ) (L : ℕ → ℕ) {c : ℝ} (small : Tendsto x atTop (𝓝 0))
    (rate : Tendsto (fun n => (L n:ℝ)*x n) atTop (𝓝 c)) :
    Tendsto (fun n => (1-x n)^(L n)) atTop (𝓝 (exp (-c))) := by
  have den := (tendsto_const_nhds (x:=(1:ℝ))).sub small
  rw [sub_zero] at den
  have left := rate.neg.div den (by norm_num)
  rw [div_one] at left
  have scaled : Tendsto (fun n => (L n:ℝ)*log (1-x n)) atTop (𝓝 (-c)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left rate.neg
    · filter_upwards [small.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n h
      have e := mul_le_mul_of_nonneg_left (rare_log_bounds h).1 (show (0:ℝ)≤L n by positivity)
      change -((L n:ℝ)*x n)/(1-x n)≤_
      simpa only [←mul_div_assoc,mul_neg] using e
    · filter_upwards [small.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n h
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left (rare_log_bounds h).2 (show (0:ℝ)≤L n by positivity)
  apply (continuous_exp.continuousAt.tendsto.comp scaled).congr'
  filter_upwards [small.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n h
  change exp ((L n:ℝ)*log (1-x n))=_
  rw [exp_nat_mul,exp_log (by linarith : 0<1-x n)]

theorem abundant_trials (x : ℕ → ℝ) (L : ℕ → ℕ) (small : Tendsto x atTop (𝓝 0))
    (rate : Tendsto (fun n => (L n:ℝ)*x n) atTop atTop) :
    Tendsto (fun n => (1-x n)^(L n)) atTop (𝓝 0) := by
  have cap := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp rate)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
  · filter_upwards [small.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n h
    exact pow_nonneg (by linarith) _
  filter_upwards [small.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n h
  have p : 0<1-x n := by linarith
  have le := mul_le_mul_of_nonneg_left (rare_log_bounds h).2 (show (0:ℝ)≤L n by positivity)
  have e := exp_le_exp.mpr le
  change _≤exp (-((L n:ℝ)*x n))
  simpa only [exp_nat_mul,exp_log p,mul_neg] using e

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.rare_log_bounds
#print axioms Green51ExactTilingMenus.bounded_trials
#print axioms Green51ExactTilingMenus.abundant_trials
