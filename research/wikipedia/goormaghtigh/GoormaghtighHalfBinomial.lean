import GoormaghtighOddDenominators
import Mathlib.Data.Nat.Choose.Central

/-! # The central binomial coefficients of the square-root truncation -/

namespace Goormaghtigh.OddLength

def coeff (k : ℕ) : ℚ := (k.centralBinom:ℚ)/4^k

theorem coeff_step (k : ℕ) : 2*((k:ℚ)+1)*coeff (k+1)=(2*k+1)*coeff k := by
  have recurrence : ((k:ℚ)+1)*(k+1).centralBinom = 2*(2*k+1)*k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  rw [coeff,coeff,pow_succ]
  field_simp
  linear_combination 2*recurrence

private theorem coeff_num (k : ℕ) : (scale k:ℚ)*coeff k=oddProduct k := by
  induction k with
  | zero => norm_num [scale,coeff,oddProduct]
  | succ k ih =>
    rw [scale,oddProduct]; push_cast
    calc
      _ = (scale k:ℚ)*(2*(k+1)*coeff (k+1)) := by ring
      _ = _ := by rw [coeff_step]; linear_combination (2*(k:ℚ)+1)*ih

theorem truncation_succ (x k : ℕ) : truncation x (k+1)=x*truncation x k+coeff (k+1) := by
  have sk : (scale k:ℚ) ≠ 0 := by exact_mod_cast (scale_pos k).ne'
  have sn : (scale (k+1):ℚ) ≠ 0 := by exact_mod_cast (scale_pos (k+1)).ne'
  unfold truncation
  apply (div_eq_iff sn).mpr
  rw [add_mul,mul_comm (coeff (k+1)),coeff_num]
  rw [numerator,scale];push_cast
  field_simp

/-- The denominator divides a pure power of four, uniformly in the integer base. -/
theorem four_power_denominator (x k : ℕ) :
    ∃ a : ℕ, truncation x k = (a:ℚ)/4^k := by
  induction k with
  | zero => exact ⟨1,by norm_num [truncation,numerator,scale]⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨4*x*a+(k+1).centralBinom,?_⟩
    rw [truncation_succ,ha,coeff,pow_succ]
    push_cast
    field_simp

end Goormaghtigh.OddLength

#print axioms Goormaghtigh.OddLength.coeff_step
#print axioms Goormaghtigh.OddLength.truncation_succ
#print axioms Goormaghtigh.OddLength.four_power_denominator
