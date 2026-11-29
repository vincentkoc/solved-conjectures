import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-! # Finite logarithmic estimates for binomial coefficients in sparse slices -/

open scoped Pointwise

namespace Green51SparseRootEntropy
open Real
theorem choose_exp_cap {n r : ℕ} (hr : 0 < r) :
    (n.choose r:ℝ) ≤ ((n:ℝ)/r)^r * Real.exp r := by
  have pos : (0:ℝ)< r := by exact_mod_cast hr
  have est := Real.pow_div_factorial_le_exp (r:ℝ) pos.le r
  calc (n.choose r:ℝ) ≤ (n:ℝ)^r/(r.factorial:ℝ) := Nat.choose_le_pow_div r n
       _ = ((n:ℝ)/r)^r*((r:ℝ)^r/r.factorial) := by rw [div_pow]; field_simp
       _ ≤ _ := mul_le_mul_of_nonneg_left est (by positivity)

theorem choose_ratio_floor {n r : ℕ} (hr : 0 < r) (room : 2*r≤ n) :
    ((n:ℝ)/(2*r))^r ≤ (n.choose r:ℝ) := by
  have p : (0:ℝ)< r := by exact_mod_cast hr
  have f : (0:ℝ)< r.factorial := by positivity
  have d : (0:ℝ)<(r:ℝ)^r := by positivity
  have fac : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have half : (n:ℝ)≤2*(n+1-r:ℕ) := by exact_mod_cast (show n≤2*(n+1-r) by omega)
  have rat : (n:ℝ)/(2*r) ≤ (n+1-r:ℕ)/(r:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) p).mpr
    nlinarith [mul_le_mul_of_nonneg_right half p.le]
  calc ((n:ℝ)/(2*r))^r ≤ ((n+1-r:ℕ)/(r:ℝ))^r := pow_le_pow_left₀ (by positivity) rat _
       _ = ((n+1-r:ℕ):ℝ)^r/(r:ℝ)^r := div_pow ..
       _ ≤ ((n+1-r:ℕ):ℝ)^r/r.factorial := div_le_div_of_nonneg_left (by positivity) f fac
       _ ≤ (n.choose r:ℝ) := Nat.pow_le_choose r n

theorem choose_log_cap {n r : ℕ} (hr : 0 < r) (hn : r≤ n) :
    Real.log (n.choose r) ≤ (r:ℝ)*Real.log ((n:ℝ)/r)+r := by
  have positive : (0:ℝ)< n.choose r := by exact_mod_cast Nat.choose_pos hn
  have pn : 0 < n := hr.trans_le hn
  have h := Real.log_le_log positive (choose_exp_cap hr)
  rwa [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_exp] at h

theorem choose_log_floor {n r : ℕ} (hr : 0 < r) (room : 2*r≤ n) :
    (r:ℝ)*Real.log ((n:ℝ)/(2*r)) ≤ Real.log (n.choose r) := by
  have pn : 0 < n := by omega
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) (choose_ratio_floor hr room)

end Green51SparseRootEntropy

#print axioms Green51SparseRootEntropy.choose_exp_cap
#print axioms Green51SparseRootEntropy.choose_ratio_floor
#print axioms Green51SparseRootEntropy.choose_log_cap
#print axioms Green51SparseRootEntropy.choose_log_floor
