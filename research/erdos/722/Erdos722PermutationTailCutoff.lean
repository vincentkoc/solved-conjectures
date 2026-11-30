import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A fixed quadratic exponential rate absorbs the union over all point permutations. -/
namespace Erdos722.UnavoidableOverlap
open Filter Asymptotics
open scoped Topology

theorem factorial_tail_cutoff {β : ℝ} (hb : 0<β) :
    ∀ᶠ n : ℕ in atTop,2*(n.factorial:ℝ)*Real.exp (-β*(n:ℝ)^2)<1/2 := by
  have logbound := Real.isLittleO_log_id_atTop.bound (show 0<β/2 by linarith)
  have natlog := tendsto_natCast_atTop_atTop.eventually logbound
  have high : ∀ᶠ n : ℕ in atTop,Real.log 4/(β/2)<(n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [natlog,high,eventually_ge_atTop 1] with n hl hh nh
  have hn : (1:ℝ)≤n := by exact_mod_cast nh
  have hp : 0<(n:ℝ) := by linarith
  have lx : Real.log n≤(β/2)*n := by
    have eq := abs_le.mp (show |Real.log n|≤β/2*n by simpa only [Real.norm_eq_abs,id_eq,abs_of_pos hp] using hl)
    exact eq.2
  have hlog := (div_lt_iff₀ (show 0<β/2 by linarith)).mp hh
  have exponent : (n:ℝ)*Real.log n-β*(n:ℝ)^2 < -Real.log 4 := by
    nlinarith [mul_le_mul_of_nonneg_left lx hp.le,mul_nonneg (sub_nonneg.mpr hn) (show 0≤β*(n:ℝ) by positivity)]
  have fact : (n.factorial:ℝ)≤(n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
  have pw : (n:ℝ)^n=Real.exp ((n:ℝ)*Real.log n) := by rw [Real.exp_nat_mul,Real.exp_log hp]
  have bound := mul_le_mul_of_nonneg_right fact (Real.exp_pos (-β*(n:ℝ)^2)).le
  rw [pw,←Real.exp_add] at bound
  have small := Real.exp_lt_exp.mpr exponent
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<4)] at small
  rw [sub_eq_add_neg,←neg_mul] at small
  simp only [neg_mul] at bound
  norm_num at small
  have joined := lt_of_le_of_lt bound small
  simp only [neg_mul] at ⊢
  linarith only [joined]

#print axioms factorial_tail_cutoff
end Erdos722.UnavoidableOverlap
