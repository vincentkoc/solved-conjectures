import Mathlib

/-! # Exponential estimates for escaping two finite families -/

open Real

namespace Green39SelectionPowerCosts

theorem first {N n t M r s : ℕ} (nn : 0<n) (tp : 0<t) (Np : 0<N) (half : 2*M*r ≤ n)
    (small : log (N:ℝ)+(r:ℝ)*log t < (s:ℝ)/2) :
    N*t.choose r*(M*r)^s < n^s := by
  have np : (0:ℝ)<n := by exact_mod_cast nn
  have pp : (0:ℝ)<N := by exact_mod_cast Np
  have hh : 2*(M:ℝ)*r ≤ n := by exact_mod_cast half
  have ratio : ((M:ℝ)*r)/n ≤ exp (-(1/2:ℝ)) := by
    apply le_trans ((div_le_iff₀ np).mpr (by linarith only [hh]) : (M:ℝ)*r/n ≤ 1/2)
    linarith only [add_one_le_exp (-(1/2:ℝ))]
  have rr := pow_le_pow_left₀ (show 0 ≤ (M:ℝ)*r/n by positivity) ratio s
  have cost : ((N:ℝ)*(t:ℝ)^r)*exp (-(1/2:ℝ))^s < 1 := by
    rw [←exp_nat_mul,show (t:ℝ)^r=exp ((r:ℝ)*log t) by rw [exp_nat_mul,exp_log (by exact_mod_cast tp)],
      ←exp_log pp,←exp_add,←exp_add,exp_lt_one_iff]
    nlinarith only [small]
  have bd := (mul_le_mul_of_nonneg_left rr (show 0≤(N:ℝ)*(t:ℝ)^r by positivity)).trans_lt cost
  rw [div_pow,←mul_div_assoc,div_lt_one (pow_pos np _)] at bd
  have cb : (t.choose r:ℝ) ≤ (t:ℝ)^r := by exact_mod_cast Nat.choose_le_pow t r
  exact_mod_cast (show ((N:ℝ)*t.choose r)*((M:ℝ)*r)^s < (n:ℝ)^s from
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cb pp.le) (by positivity)).trans_lt bd)

theorem second {N n r v : ℕ} (nn : 0<n) (Np : 0<N) (fit : r≤n)
    (small : log (N:ℝ)*n < (r:ℝ)*v) : N*(n-r)^v < n^v := by
  have np : (0:ℝ)<n := by exact_mod_cast nn
  have pp : (0:ℝ)<N := by exact_mod_cast Np
  have rv : 0 ≤ ((n-r:ℕ):ℝ)/n := by positivity
  have rat : ((n-r:ℕ):ℝ)/n ≤ exp (-(r:ℝ)/n) := by
    rw [Nat.cast_sub fit,sub_div,div_self np.ne']
    rw [neg_div]
    linarith only [add_one_le_exp (-((r:ℝ)/n))]
  have cmp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ rv rat v) pp.le
  have last : (N:ℝ)*exp (-(r:ℝ)/n)^v < 1 := by
    rw [←exp_nat_mul,←exp_log pp,←exp_add,exp_lt_one_iff]
    have hr := (lt_div_iff₀ np).mpr small
    linarith only [hr,show (v:ℝ)*(-(r:ℝ)/n) = -((r:ℝ)*v/n) by ring]
  have bd := cmp.trans_lt last
  rw [div_pow,←mul_div_assoc,div_lt_one (pow_pos np _)] at bd
  exact_mod_cast bd

#print axioms first
#print axioms second

end Green39SelectionPowerCosts
