import Mathlib

/-! # A uniform subset avoids a fixed block less often than independent draws -/

open Real

namespace Green39BinomialAvoidance

theorem choose_cross (m p k : ℕ) (le : m≤p) : m.choose k*p^k ≤ p.choose k*m^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases big : m<k+1
    · simp [Nat.choose_eq_zero_of_lt big]
    have km : k ≤ m := by omega
    have kp := km.trans le
    have step : (m-k)*p ≤ (p-k)*m := by
      zify [km,kp]
      have hm : (m:ℤ) ≤ p := by exact_mod_cast le
      nlinarith [mul_nonneg (show (0:ℤ) ≤ k by positivity) (sub_nonneg.mpr hm)]
    apply (Nat.mul_le_mul_right_iff (by omega : 0<k+1)).mp
    calc
      m.choose (k+1)*p^(k+1)*(k+1) = (m.choose (k+1)*(k+1))*p^k*p := by rw [pow_succ];ring
      _ = (m.choose k*p^k)*((m-k)*p) := by rw [Nat.choose_succ_right_eq];ring
      _ ≤ (p.choose k*m^k)*((p-k)*m) := Nat.mul_le_mul ih step
      _ = (p.choose (k+1)*(k+1))*m^k*m := by rw [Nat.choose_succ_right_eq];ring
      _ = p.choose (k+1)*m^(k+1)*(k+1) := by rw [pow_succ];ring

theorem avoid_exp {p m k : ℕ} (pos : 0<p) (fit : k≤p) (le : m≤p) :
    (m.choose k:ℝ)/(p.choose k:ℝ) ≤ exp (-((p:ℝ)-m)*k/p) := by
  have den : 0<(p.choose k:ℝ) := by exact_mod_cast Nat.choose_pos fit
  have pp : (0:ℝ)<p := by exact_mod_cast pos
  have cross : (m.choose k:ℝ)*(p:ℝ)^k ≤ (p.choose k:ℝ)*(m:ℝ)^k := by exact_mod_cast choose_cross m p k le
  calc
    _ ≤ ((m:ℝ)/p)^k := by
      rw [div_pow,div_le_div_iff₀ den (pow_pos pp k)]
      linarith only [cross]
    _ ≤ (exp (-((p:ℝ)-m)/p))^k := by
      apply pow_le_pow_left₀ (by positivity)
      have bound := add_one_le_exp (-((p:ℝ)-m)/p)
      have eq : -((p:ℝ)-m)/p + 1=m/p := by field_simp;ring
      rwa [eq] at bound
    _ = _ := by rw [← exp_nat_mul];congr 1;ring

#print axioms choose_cross
#print axioms avoid_exp

end Green39BinomialAvoidance
