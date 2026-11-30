import Erdos478TernaryGapBlocks

/-! Derivatives of the centered ternary factorial gaps have one remaining
quadratic factor after the linear factors at the three base-field points. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharP K 3]

def ternaryCore : K[X] := X ^ 3 - X

theorem ternary_core_derivative : derivative (ternaryCore (K := K)) = -1 := by
  have zero : ((3 : ℕ) : K[X]) = 0 := CharP.cast_eq_zero K[X] 3
  rw [ternaryCore, derivative_sub, derivative_X_pow, derivative_X, C_eq_natCast, zero, zero_mul, zero_sub]

theorem first_gap_derivative (m : ℕ) :
    derivative (X * ternaryCore (K := K) ^ (m + 1) - 1) =
      ternaryCore ^ m * X * (X ^ 2 - 1 - ((m : K[X]) + 1)) := by
  rw [derivative_sub, derivative_one, sub_zero, derivative_mul, derivative_X, one_mul,
    derivative_pow_succ, ternary_core_derivative, C_add, C_eq_natCast, C_1, pow_succ]
  unfold ternaryCore
  ring

theorem second_gap_derivative (m : ℕ) :
    derivative ((X ^ 2 - 1) * ternaryCore (K := K) ^ (m + 1) - 1) =
      -(ternaryCore ^ m * (X ^ 2 - 1) * (X ^ 2 + ((m : K[X]) + 1))) := by
  have zero : (3 : K[X]) = 0 := by simpa using (CharP.cast_eq_zero K[X] 3)
  rw [derivative_sub, derivative_one, sub_zero, derivative_mul, derivative_sub, derivative_one,
    sub_zero, derivative_X_pow, C_eq_natCast, derivative_pow_succ, ternary_core_derivative,
    C_add, C_eq_natCast, C_1, pow_succ (ternaryCore (K := K)) m]
  unfold ternaryCore
  linear_combination (X ^ 3 - X) ^ m * (X ^ 2 - 1) * X ^ 2 * zero

#print axioms ternaryCore
#print axioms ternary_core_derivative
#print axioms first_gap_derivative
#print axioms second_gap_derivative
end
end Erdos478.PrimeLengthSieve
