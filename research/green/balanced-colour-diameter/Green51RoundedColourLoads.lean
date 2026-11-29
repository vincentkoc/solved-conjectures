import Green51SmallSamplingLoads

/-! # Rounding the balanced cell size changes the critical exponent by a vanishing amount -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

theorem real_quota_bounds (N L : ℕ) (lp : 0<L) :
    ((N/L:ℕ):ℝ) ≤ (N:ℝ)/L ∧ (N:ℝ)/L < ((N/L:ℕ):ℝ)+1 := by
  refine ⟨Nat.cast_div_le, (div_lt_iff₀ (by exact_mod_cast lp : 0<(L:ℝ))).mpr ?_⟩
  exact_mod_cast (show N<(N/L+1)*L by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ N lp)

theorem quota_load_rounding (N L : ℕ) (np : 0<N) (lp : 0<L) :
    let k : ℝ := (N/L:ℕ)
    let x := (N:ℝ)/L
    0 ≤ (N:ℝ)/(2*(L:ℝ)^2)-k^2/(2*N) ∧
      (N:ℝ)/(2*(L:ℝ)^2)-k^2/(2*N) ≤ x/N := by
  intro k x
  obtain ⟨lo,hi⟩ := real_quota_bounds N L lp
  change k ≤ x at lo
  change x < k+1 at hi
  have pn : 0<(N:ℝ) := by exact_mod_cast np
  have pl : 0<(L:ℝ) := by exact_mod_cast lp
  have kn : 0≤k := Nat.cast_nonneg _
  have xp : 0≤x := lo.trans' kn
  have eq' : (N:ℝ)/(2*(L:ℝ)^2)=x^2/(2*N) := by dsimp [x]; field_simp <;> ring
  rw [eq',←sub_div]
  constructor
  · exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ kn lo 2)) (by positivity)
  · rw [div_le_div_iff₀ (by positivity) pn]
    have aux : x^2-k^2 ≤ 2*x := by
      nlinarith only [mul_nonneg (show 0≤k+1-x by linarith) (add_nonneg xp kn),lo]
    nlinarith only [mul_le_mul_of_nonneg_right aux pn.le]

theorem logarithmic_site_bound (N L : ℕ) (np : 2 ≤ N) (lp : 1 ≤ L) (cap : L ≤ N) :
    log ((L*(N-1):ℕ):ℝ) ≤ 2*log (N:ℝ) := by
  have pos : 0<L*(N-1) := Nat.mul_pos (by omega) (by omega)
  have le' : L*(N-1) ≤ N^2 := by
    rw [sq]; exact Nat.mul_le_mul cap (Nat.sub_le _ _)
  have h := log_le_log (show (0:ℝ)<((L*(N-1):ℕ):ℝ) by exact_mod_cast pos)
    (show ((L*(N-1):ℕ):ℝ) ≤ (N:ℝ)^2 by exact_mod_cast le')
  simpa only [Real.log_pow,Nat.cast_ofNat] using h

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.real_quota_bounds
#print axioms Green51BalancedOmissions.quota_load_rounding
#print axioms Green51BalancedOmissions.logarithmic_site_bound
