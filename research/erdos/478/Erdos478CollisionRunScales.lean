import Erdos478LogarithmicRunBounds

/-! Growth of the two window scales, with an elementary reciprocal
bound for the exceptional fraction at large horizons. -/
namespace Erdos478.CollisionRuns
open Filter Topology
noncomputable section

theorem log_length_grows : Tendsto logLength atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [eventually_ge_atTop (2^n : ℕ),eventually_gt_atTop (0:ℕ)] with T ge pos
  exact (Nat.le_log_iff_pow_le (by decide) pos.ne').mpr ge

theorem allowance_quarter {n : ℕ} (large : 20≤n) : Nat.clog 2 (n+1)≤n/4 := by
  have step (j : ℕ) (hj : 5≤j) : 4*(j+1)≤2^j := by
    induction j,hj using Nat.le_induction with
    | base => decide
    | succ j hj prev => rw [pow_succ];omega
  apply Nat.clog_le_of_le_pow
  exact (show n+1≤4*(n/4+1) by omega).trans (step _ (by omega))

theorem hit_length_grows : Tendsto hitLength atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [log_length_grows.eventually_ge_atTop (max 20 (2*c))] with T h
  have large := (le_max_left 20 (2*c)).trans h
  have enough := (le_max_right 20 (2*c)).trans h
  have u := allowance_quarter large
  unfold hitLength logAllowance
  omega

theorem reciprocal_run_error {T : ℕ} (h : 0<hitLength T) :
    runError T (hitLength T) (missLength T)≤2/((logLength T+1:ℕ):ℝ) := by
  let n : ℝ := ((logLength T+1:ℕ):ℝ)
  have pos : 0<n := by dsimp [n];positivity
  have le : n≤Real.exp n := (by linarith [Real.add_one_le_exp n] : n≤Real.exp n)
  have bd := one_div_le_one_div_of_le pos le
  rw [one_div (Real.exp n),←Real.exp_neg] at bd
  apply (logarithmic_run_error h).trans
  change Real.exp (-n)+1/n≤2/n
  rw [show (2:ℝ)/n=1/n+1/n by ring]
  exact add_le_add bd le_rfl

#print axioms log_length_grows
#print axioms allowance_quarter
#print axioms hit_length_grows
#print axioms reciprocal_run_error
end
end Erdos478.CollisionRuns
