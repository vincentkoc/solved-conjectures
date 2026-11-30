import PittelFiniteEndpoint
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Uniform numerical estimates over a closed interval of mean degrees -/

open Filter
open scoped Topology
namespace Arxiv.«2406.10319».RankCollisions

theorem interval_margin {x : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 14/5) :
    x + Real.exp (-x) - 36/100 + 3/1000 ≤ (3/2-1/1000)*Real.sqrt x := by
  let a := (14/5-x)/(9/5)
  let b := (x-1)/(9/5)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hx') (by norm_num)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hx) (by norm_num)
  have hsum : a+b=1 := by dsimp [a,b]; ring
  have e1 : Real.exp (-1) ≤ 37/100 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_gt_d9]
  have e2 : Real.exp (-(14/5)) ≤ 63/1000 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    have t := Real.sum_le_exp_of_nonneg (x:=(14/5:ℝ)) (by norm_num) 8
    norm_num [Finset.sum_range_succ,Nat.factorial] at t
    linarith only [t]
  have convex := convexOn_exp.2 (Set.mem_univ (-1:ℝ)) (Set.mem_univ (-(14/5):ℝ)) ha hb hsum
  simp only [smul_eq_mul] at convex
  rw [show a*(-1)+b*(-(14/5)) = -x by dsimp [a,b]; ring] at convex
  have expo := convex.trans (add_le_add (mul_le_mul_of_nonneg_left e1 ha)
    (mul_le_mul_of_nonneg_left e2 hb))
  have root : a+b*(1673/1000) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    dsimp [a,b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
  dsimp [a,b] at expo root
  linarith only [expo,root,hx,hx']

theorem idle_rate_le (n : ℕ) (p : unitInterval) :
    (1-(p:ℝ))^n ≤ Real.exp (-(n*(p:ℝ))) := by
  rw [← mul_neg,Real.exp_nat_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr p.2.2)
  linarith only [Real.add_one_le_exp (-(p:ℝ))]

theorem absent_floor : ∀ᶠ n : ℕ in atTop, ∀ p : unitInterval,
    36/100 ≤ (1-activeProb n p/n)^n := by
  have lim := Real.tendsto_one_add_div_pow_exp (-1)
  have lower : 36/100 < Real.exp (-1) := by
    rw [Real.exp_neg,inv_eq_one_div,lt_div_iff₀ (Real.exp_pos _)]
    linarith only [Real.exp_one_lt_d9]
  filter_upwards [lim.eventually_const_lt lower,eventually_ge_atTop 1] with n h hn p
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have a : activeProb n p ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  refine h.le.trans (pow_le_pow_left₀ ?_ ?_ n)
  · rw [neg_div,← sub_eq_add_neg]; exact sub_nonneg.mpr ((div_le_one hn0).mpr hn')
  · rw [neg_div,← sub_eq_add_neg]
    exact sub_le_sub_left (div_le_div_of_nonneg_right a hn0.le) _

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.interval_margin
#print axioms Arxiv.«2406.10319».RankCollisions.idle_rate_le
#print axioms Arxiv.«2406.10319».RankCollisions.absent_floor
