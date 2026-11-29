import Mathlib

/-! # Transferring exponential probability bounds to the double logarithm -/

open scoped Pointwise

open Real Filter
open scoped Topology
namespace Green51PartitionFailure

theorem log_squeeze {u v w : ℕ → ℝ} {a : ℝ}
    (bounds : ∀ᶠ n in atTop,0 < u n ∧ exp (-(v n)) ≤ w n ∧ w n ≤ exp (-(u n)))
    (lo : Tendsto (fun n : ℕ => log (u n)/(n:ℝ)) atTop (𝓝 a))
    (hi : Tendsto (fun n : ℕ => log (v n)/(n:ℝ)) atTop (𝓝 a)) :
    Tendsto (fun n : ℕ => log (-log (w n))/(n:ℝ)) atTop (𝓝 a) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
  · filter_upwards [bounds] with n ⟨up,hv,hu⟩
    have wp := (exp_pos _).trans_le hv
    have le := log_le_log wp hu
    rw [log_exp] at le
    exact div_le_div_of_nonneg_right (log_le_log up (by linarith)) (by positivity)
  · filter_upwards [bounds] with n ⟨up,hv,hu⟩
    have wp := (exp_pos _).trans_le hv
    have lower := log_le_log wp hu
    have upper := log_le_log (exp_pos _) hv
    rw [log_exp] at lower upper
    exact div_le_div_of_nonneg_right (log_le_log (by linarith) (by linarith)) (by positivity)

theorem exponential_comparison {u v : ℕ → ℝ} {a b : ℝ} (gap : a < b)
    (pos : ∀ᶠ n in atTop,0 < u n ∧ 0 < v n)
    (lo : Tendsto (fun n : ℕ => log (u n)/(n:ℝ)) atTop (𝓝 a))
    (hi : Tendsto (fun n : ℕ => log (v n)/(n:ℝ)) atTop (𝓝 b)) :
    ∀ᶠ n in atTop,u n ≤ v n := by
  filter_upwards [pos,lo.eventually_lt hi gap,eventually_ge_atTop 1] with n pn cmp hn
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  have logs := (div_lt_div_iff_of_pos_right nr).mp cmp
  exact ((log_lt_log_iff pn.1 pn.2).mp logs).le

end Green51PartitionFailure

#print axioms Green51PartitionFailure.log_squeeze
#print axioms Green51PartitionFailure.exponential_comparison
