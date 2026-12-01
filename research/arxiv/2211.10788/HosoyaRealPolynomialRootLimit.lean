import Mathlib

/-! The leading polynomial part approximates the positive real square root with vanishing error. -/
namespace Arxiv.«2211.10788».HosoyaMixedRank
open Polynomial Filter
open scoped Topology

theorem sqrt_gap_le (a b : ℝ) (ha : 0≤a) (hb : 0<b) :
    |Real.sqrt a-b| ≤ |(a-b^2)/b| := by
  have h : (Real.sqrt a-b)*(Real.sqrt a+b)=a-b^2 := by
    nlinarith [Real.sq_sqrt ha]
  rw [abs_div,abs_of_pos hb,le_div_iff₀ hb,←h,abs_mul,
    abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) hb.le)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg a)) (abs_nonneg _)

theorem sqrt_polynomial_error (p q : ℝ[X]) (gp : 0<p.degree) (lp : 0≤p.leadingCoeff)
    (gq : 0<q.degree) (lq : 0≤q.leadingCoeff) (gap : (p-q^2).degree<q.degree) :
    Tendsto (fun x : ℝ => Real.sqrt (p.eval x)-q.eval x) atTop (𝓝 0) := by
  have lim := ((p-q^2).div_tendsto_atTop_zero_of_degree_lt q gap).abs
  rw [tendsto_zero_iff_abs_tendsto_zero]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using lim)
    (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [(p.tendsto_atTop_of_leadingCoeff_nonneg gp lp).eventually_gt_atTop 0,
    (q.tendsto_atTop_of_leadingCoeff_nonneg gq lq).eventually_gt_atTop 0] with x hp hq
  simpa only [eval_sub,eval_pow] using sqrt_gap_le (p.eval x) (q.eval x) hp.le hq

#print axioms sqrt_polynomial_error
end Arxiv.«2211.10788».HosoyaMixedRank
