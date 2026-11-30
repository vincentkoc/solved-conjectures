import QuasiperfectSupportCount
import CunninghamJonesUniformDivisors

/-! # Uniform prime-support counts at the quarter-power scale -/

open Finset Nat

namespace QuasiperfectNumbers.DivisorSpacing

/-- For every divisor below T^(2k), at most (T+1)T integers through T^(4k)
are supported on its primes, once T clears an explicit threshold. -/
theorem supported_at_scale (T k d : ℕ) (hk : 0 < k) (hd : d ≠ 0) (hs : d ≤ T^(2*k))
    (ht : 2^(2^(3*(8*k*k+1))) ≤ T) :
    ((Finset.Icc 1 (T^(4*k))).filter (fun e ↦ e.primeFactors ⊆ d.primeFactors)).card ≤
        (T+1)*T := by
  have hp : d^(4*k) ≤ T^(8*k*k) := by
    calc
      _ ≤ (T^(2*k))^(4*k) := Nat.pow_le_pow_left hs _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  have hcard := CunninghamChain.JonesOrderSparsity.divisors_pow_le
    (N := T) (B := 8*k*k) (K := 1) (by decide) (pow_pos (Nat.pos_of_ne_zero hd) _) hp (by simpa using ht)
  exact (support_count T d (4*k) hd (by omega)).trans
    (Nat.mul_le_mul_left _ (by simpa using hcard))

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.supported_at_scale
