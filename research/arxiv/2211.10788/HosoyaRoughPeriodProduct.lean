import HosoyaShiftedPrimeMultiple

/-! Product and logarithmic bounds for a common multiple of the shifted primes. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset

def totalFactors (Z T K : ℕ) : ℕ := ∑ k ∈ range (K+1), (largeShiftFactors Z T k).card

theorem shiftedMultiple_pos (Z T K : ℕ) : 0 < shiftedMultiple Z T K := by
  apply Nat.mul_pos
  · exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  · exact prod_pos fun k _ => prod_pos fun q hq => (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos

theorem shiftedMultiple_bound (Z T K : ℕ) (hz : 1 ≤ Z) :
    shiftedMultiple Z T K ≤ Z^(T+totalFactors Z T K) := by
  rw [shiftedMultiple,pow_add]
  apply Nat.mul_le_mul (smoothPart_le Z T hz)
  rw [totalFactors,←prod_pow_eq_pow_sum]
  apply prod_le_prod'
  intro k _
  calc
    _ ≤ ∏ _q ∈ largeShiftFactors Z T k,Z := prod_le_prod' (fun q mem =>
      (Nat.le_of_mem_primesLE (mem_filter.mp mem).1).trans (Nat.div_le_self ..))
    _ = _ := by simp

theorem shiftedMultiple_log (Z T K : ℕ) (hz : 1 ≤ Z) :
    Real.log (shiftedMultiple Z T K:ℝ) ≤ ((T:ℝ)+totalFactors Z T K)*Real.log Z := by
  have h := Real.log_le_log (show 0<(shiftedMultiple Z T K:ℝ) by exact_mod_cast shiftedMultiple_pos Z T K)
    (show (shiftedMultiple Z T K:ℝ)≤(Z^(T+totalFactors Z T K):ℕ) by exact_mod_cast shiftedMultiple_bound Z T K hz)
  simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_add] using h

#print axioms shiftedMultiple_log
end Arxiv.«2211.10788».RoughReturns
