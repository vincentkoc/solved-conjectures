import Mathlib

/-! # Elementary logarithmic bounds for the number of extensions of a fixed core -/

open Real

namespace Green39BinomialTemplateEntropy

theorem lower {n r : ℕ} (hr : 0<r) (fit : r≤n) :
    (r:ℝ)*log (((n+1-r:ℕ):ℝ)/r) ≤ log (n.choose r) := by
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have tail : 0<((n+1-r:ℕ):ℝ) := by exact_mod_cast (show 0<n+1-r by omega)
  have fact : (r.factorial:ℝ)≤(r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have fp : 0<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have power : (((n+1-r:ℕ):ℝ)/r)^r ≤ n.choose r := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (by positivity) fp fact).trans (Nat.pow_le_choose r n)
  rw [←log_pow]
  exact log_le_log (pow_pos (div_pos tail rp) _) power

theorem upper {n r : ℕ} (hr : 0<r) (fit : r≤n) :
    log (n.choose r) ≤ (r:ℝ)*(1+log ((n:ℝ)/r)) := by
  have rp : 0<(r:ℝ) := by exact_mod_cast hr
  have np : 0<(n:ℝ) := by exact_mod_cast hr.trans_le fit
  have cp : 0<(n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos fit
  have fp : 0<(r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have term : (r:ℝ)^r/r.factorial ≤ exp r := Real.pow_div_factorial_le_exp (r:ℝ) rp.le r
  have power : (n.choose r:ℝ) ≤ ((n:ℝ)/r)^r*exp r := calc
    _ ≤ (n:ℝ)^r/r.factorial := Nat.choose_le_pow_div r n
    _ = ((n:ℝ)/r)^r*((r:ℝ)^r/r.factorial) := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left term (by positivity)
  have h := log_le_log cp power
  rw [log_mul (pow_pos (div_pos np rp) _).ne' (exp_pos _).ne', log_pow, log_exp] at h
  linarith only [h]

#print axioms lower
#print axioms upper

end Green39BinomialTemplateEntropy
