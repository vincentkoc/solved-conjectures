import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Group the factors of a falling factorial in characteristic three.
The two possible nonzero residue classes of the length give centered odd
polynomials before subtracting one. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

variable {K : Type*} [Field K] [CharP K 3]

private theorem three_zero : (3 : K[X]) = 0 := by
  simpa using (CharP.cast_eq_zero K[X] 3)

private theorem full_triple (x : K[X]) : x * (x - 1) * (x - (1 + 1)) = x ^ 3 - x := by
  linear_combination (x - x ^ 2) * (three_zero (K := K))

theorem ternary_blocks (m : ℕ) :
    descPochhammer K (3 * m) = (X ^ 3 - X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by omega,
      descPochhammer_succ_right, descPochhammer_succ_right, descPochhammer_succ_right, ih]
    push_cast
    simp only [three_zero, zero_mul, zero_add, sub_zero]
    rw [pow_succ]
    linear_combination (X ^ 3 - X) ^ m * (full_triple (K := K) X)

theorem ternary_first_remainder (m : ℕ) :
    descPochhammer K (3 * m + 1) = X * (X ^ 3 - X) ^ m := by
  rw [descPochhammer_succ_right, ternary_blocks]
  push_cast
  simp [three_zero, mul_comm]

theorem ternary_second_remainder (m : ℕ) :
    descPochhammer K (3 * m + 2) =
      ((X + 1) ^ 2 - 1) * ((X + 1) ^ 3 - (X + 1)) ^ m := by
  have cubic : (X + 1 : K[X]) ^ 3 - (X + 1) = X ^ 3 - X := by
    linear_combination (X ^ 2 + X) * (three_zero (K := K))
  have quad : (X + 1 : K[X]) ^ 2 - 1 = X * (X - 1) := by
    linear_combination X * (three_zero (K := K))
  rw [show 3 * m + 2 = 3 * m + 1 + 1 by omega, descPochhammer_succ_right,
    ternary_first_remainder, cubic, quad]
  push_cast
  simp only [three_zero, zero_mul, zero_add]
  ring

#print axioms ternary_blocks
#print axioms ternary_first_remainder
#print axioms ternary_second_remainder
end
end Erdos478.PrimeLengthSieve
