import CunninghamFactorialLogComparison
import CunninghamLiftingConstant

/-! A uniform finite-cutoff estimate for the fixed-divisor quotient. -/
namespace CunninghamChain.PairedFixedDivisor
open Real
noncomputable section

theorem factorial_remainder {k r : ℕ} (hr : 2 ≤ r) (rk : r ≤ k+1) (sq : k<r^2) :
    |log (excessFactor k)-(k:ℝ)*liftingConstant| ≤
      (2*(Nat.log 2 k+1:ℕ)+1)*log 4*r + ((k/r:ℕ):ℝ)*log (k+1:ℕ) +
      4*(k:ℝ)*tailPotential r := by
  have s := abs_le.mp (small_prime_error k r)
  change -_ ≤ partialExcess k r-k*liftSum r ∧ partialExcess k r-k*liftSum r ≤ _ at s
  have t := large_prime_error hr rk sq
  have b := liftingConstant_error hr
  have lo := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) b.1
  have hi := mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (α:=ℝ) k)
  have gap := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (k/r)) (log_natCast_nonneg (k+1))
  have tail := hi.trans' lo
  rw [log_excessFactor,abs_le]
  constructor <;> nlinarith [s.1,s.2,t.1,t.2]

#print axioms factorial_remainder
end
end CunninghamChain.PairedFixedDivisor
