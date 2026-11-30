import PittelEdgeRegime
import PittelDegreeInterval

/-! # Uniform decay of the original stable-market event up to degree 14/5 -/

open Filter MeasureTheory StableMarriage
open scoped ENNReal Topology
namespace Arxiv.«2406.10319».RankCollisions

theorem uniform_sparse_bound : ∀ᶠ n : ℕ in atTop, ∀ p : unitInterval, n*(p:ℝ) ≤ 14/5 →
    marketLaw n p (hyperbolaEvent n p (1/1000)) ≤ ENNReal.ofReal (4800000/n) := by
  filter_upwards [absent_floor,eventually_gt_atTop 0] with n floor hn p top
  by_cases small : n*(p:ℝ) ≤ 1
  · exact (sparse_edge_bound hn p small).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)))
  · have h := interval_margin (le_of_not_ge small) top
    have b := normalized_bound hn p (1/1000) (u:=1/1000) (by norm_num) top
      (by linarith only [h,idle_rate_le n p,floor p])
    convert b using 2 <;> norm_num

theorem original_sparse_limit :
    Tendsto (fun n : ℕ => ⨆ p : {p : unitInterval // (p:ℝ) ≤ (14/5:ℝ)/n},
      marketLaw n p.1 (hyperbolaEvent n p.1 (1/1000))) atTop (𝓝 0) := by
  have upper := ENNReal.tendsto_ofReal (tendsto_const_div_atTop_nhds_zero_nat (4800000:ℝ))
  rw [ENNReal.ofReal_zero] at upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · exact Filter.Eventually.of_forall fun _ => bot_le
  · filter_upwards [uniform_sparse_bound,eventually_gt_atTop 0] with n h hn
    refine iSup_le fun p => h p.1 ?_
    have nr : (0:ℝ)<n := by exact_mod_cast hn
    simpa only [mul_comm] using (le_div_iff₀ nr).mp p.2

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.uniform_sparse_bound
#print axioms Arxiv.«2406.10319».RankCollisions.original_sparse_limit
