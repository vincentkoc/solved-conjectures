import Erdos478TernaryGapDerivative
import Erdos478OddRootEvaluations

/-! The two conjugate evaluations at a square root of minus one in
characteristic three. Their product detects the nontrivial square class. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharP K 3]

theorem ternary_core_at_i {i : K} (hi : i ^ 2 = -1) : i ^ 3 - i = i := by
  have z : (3 : K) = 0 := by simpa using (CharP.cast_eq_zero K 3)
  linear_combination i * hi - i * z

private theorem ternary_two : (1 : K) - (-1) = -1 := by
  have z : (3 : K) = 0 := by simpa using (CharP.cast_eq_zero K 3)
  linear_combination z

theorem odd_imaginary_pair {i : K} (hi : i ^ 2 = -1) {n : ℕ} (odd : Odd n) :
    (i ^ n - 1) * ((-i) ^ n - 1) = -1 := by
  have square : (i ^ n) ^ 2 = -1 := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, hi, odd.neg_one_pow]
  calc
    _ = 1 - (i ^ n) ^ 2 := by rw [odd.neg_pow]; ring
    _ = -1 := by rw [square, ternary_two]

theorem first_critical_pair {i : K} (hi : i ^ 2 = -1) {m : ℕ} (even : Even m) :
    (i * (i ^ 3 - i) ^ m - 1) * ((-i) * ((-i) ^ 3 - (-i)) ^ m - 1) = -1 := by
  have anti : (-i) ^ 2 = -1 := by simpa using hi
  rw [ternary_core_at_i hi, ternary_core_at_i anti, ← pow_succ', ← pow_succ']
  exact odd_imaginary_pair hi (even.add_one)

theorem second_critical_pair {i : K} (hi : i ^ 2 = -1) {m : ℕ} (odd : Odd m) :
    ((i ^ 2 - 1) * (i ^ 3 - i) ^ m - 1) *
      (((-i) ^ 2 - 1) * ((-i) ^ 3 - (-i)) ^ m - 1) = -1 := by
  have anti : (-i) ^ 2 = -1 := by simpa using hi
  have unity : (-1 : K) - 1 = 1 := by linear_combination -ternary_two (K := K)
  rw [ternary_core_at_i hi, ternary_core_at_i anti, hi, anti, unity, one_mul, one_mul]
  exact odd_imaginary_pair hi odd

#print axioms ternary_core_at_i
#print axioms odd_imaginary_pair
#print axioms first_critical_pair
#print axioms second_critical_pair
end
end Erdos478.PrimeLengthSieve
