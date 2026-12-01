import Green49LiteralBallBudget
import Green49RoundedShellBudgets

/-! # The size-constrained subspace rank for Hamming-ball inputs in Green 49 -/

open Real Filter
open scoped Topology
namespace Green49BallBudgetRates

open Green49LiteralBallBudget Green49EntropyVolumeLimits Green49OutsideShellProfile
open Green49BinomialModeBounds Green49BallCoordinateSections

/-- Natural logarithms put the integral subgroup rank within one bit of the ball volume. -/
theorem rank_window (n r : ℕ) :
    (allowedRank n r:ℝ)*log 2 ≤ log (volume n r) ∧
    log (volume n r) < ((allowedRank n r:ℝ)+1)*log 2 := by
  have h := Nat.pow_log_le_self 2 (ball_pos n r).ne'
  have g := Nat.lt_pow_succ_log_self (by decide : 1<2) (ball n r).card
  change 2^allowedRank n r ≤ (ball n r).card at h
  change (ball n r).card < 2^(allowedRank n r+1) at g
  rw [ball_count] at h g
  have small : (2:ℝ)^allowedRank n r ≤ volume n r := by exact_mod_cast h
  have big : (volume n r:ℝ) < 2^(allowedRank n r+1) := by exact_mod_cast g
  constructor
  · simpa only [log_pow] using log_le_log (by positivity) small
  · simpa only [log_pow,Nat.cast_add_one] using log_lt_log (by exact_mod_cast volume_pos _ _) big

theorem budget_rank_rate (R : ℕ → ℕ) {p : ℝ} (pp : 0<p) (ph : p<1/2)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p)) :
    Tendsto (fun n => (allowedRank n (R n):ℝ)/n) atTop (𝓝 (binEntropy p/log 2)) := by
  have cost := volume_rate id R pp ph tendsto_id radius
  have rate : Tendsto (fun n : ℕ => log (volume n (R n))/n/log 2) atTop (𝓝 (binEntropy p/log 2)) :=
    cost.div_const _
  have inv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using rate.sub inv) rate
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have lp : 0<log 2 := log_pos (by norm_num)
    obtain ⟨lower,upper⟩ := rank_window n (R n)
    field_simp
    nlinarith

theorem complement_rate (R : ℕ → ℕ) {p : ℝ} (pp : 0<p) (ph : p<1/2)
    (radius : Tendsto (fun n => (R n:ℝ)/n) atTop (𝓝 p)) :
    0 < 1-binEntropy p/log 2 ∧ Tendsto (fun n => ((n-allowedRank n (R n):ℕ):ℝ)/n)
      atTop (𝓝 (1-binEntropy p/log 2)) := by
  have lp : 0<log 2 := log_pos (by norm_num)
  refine ⟨sub_pos.mpr ((div_lt_one lp).mpr (binEntropy_lt_log_two.mpr (by linarith))), ?_⟩
  apply ((tendsto_const_nhds (x := (1:ℝ))).sub (budget_rank_rate R pp ph radius)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [Nat.cast_sub (rank_fits n _)]
  have np : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  field_simp

end Green49BallBudgetRates

#print axioms Green49BallBudgetRates.rank_window
#print axioms Green49BallBudgetRates.complement_rate
