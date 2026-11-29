import CunninghamFactorialHyperbola
import Mathlib.NumberTheory.Chebyshev

/-! The exact logarithm of the quotient and the contribution from
primes on either side of an arbitrary square-root cutoff. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset Real
noncomputable section

def excessFactor (k : ℕ) := fixedDivisor k/factorialPart k

def partialExcess (k r : ℕ) : ℝ := ∑ p ∈ r.primesLE,excess k p*log p

private theorem log_power_product (k : ℕ) (e : ℕ → ℕ) :
    log ((∏ p∈(k+1).primesLE,p^(e p):ℕ):ℝ) =
      ∑ p∈(k+1).primesLE,(e p:ℝ)*log p := by
  push_cast
  rw [log_prod (fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero))]
  simp [log_pow]

theorem log_excessFactor (k : ℕ) :
    log (excessFactor k)=partialExcess k (k+1) := by
  have pos : (factorialPart k:ℝ)≠0 := by exact_mod_cast (factorialPart_pos k).ne'
  rw [excessFactor,Nat.cast_div (factorialPart_dvd_fixed k) pos,log_div (by exact_mod_cast (fixed_positive k).ne') pos,
    fixedDivisor,factorialPart,log_power_product,log_power_product,←sum_sub_distrib]
  simp [partialExcess,excess,sub_mul]

theorem small_prime_error (k r : ℕ) :
    |partialExcess k r-k*(∑ p∈r.primesLE,liftWeight p*log p)| ≤
      (2*(Nat.log 2 k+1:ℕ)+1)*log 4*r := by
  let A : ℝ := 2*(Nat.log 2 k+1:ℕ)+1
  have nn : 0 ≤ A := by dsimp [A];positivity
  rw [partialExcess,mul_sum,←sum_sub_distrib]
  calc
    _ ≤ ∑ p∈r.primesLE,|(excess k p-k*liftWeight p)*log p| := by
      simpa only [sub_mul,mul_assoc] using abs_sum_le_sum_abs
        (fun p : ℕ => (excess k p-k*liftWeight p)*log p) r.primesLE
    _ ≤ ∑ p∈r.primesLE,A*log p :=
      sum_le_sum fun p hp => by rw [abs_mul,abs_of_nonneg (log_natCast_nonneg p)]
                                exact mul_le_mul_of_nonneg_right
                                  (excess_approx k (Nat.prime_of_mem_primesLE hp)) (log_natCast_nonneg p)
    _ ≤ _ := by
      rw [←mul_sum,←Chebyshev.theta_eq_sum_primesLE_log]
      simpa [A,mul_assoc] using mul_le_mul_of_nonneg_left
        (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg r)) nn

theorem large_prime_error {k r : ℕ} (hr : 2 ≤ r) (rk : r ≤ k+1) (sq : k<r^2) :
    0 ≤ partialExcess k (k+1)-partialExcess k r ∧
    partialExcess k (k+1)-partialExcess k r ≤ ((k/r:ℕ):ℝ)*log (k+1:ℕ) := by
  let S := (k+1).primesLE \ r.primesLE
  have lhs : partialExcess k (k+1)-partialExcess k r=∑ p∈S,excess k p*log p := by
    simpa [partialExcess,S] using (eq_sub_of_add_eq (sum_sdiff (f:=fun p : ℕ => excess k p*log p)
      (Nat.primesLE_mono rk))).symm
  have range (p : ℕ) (h : p∈S) : r<p ∧ p ≤ k+1 ∧ p.Prime := by
    rcases mem_sdiff.mp h with ⟨hb,notmem⟩
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hb
    exact ⟨lt_of_not_ge fun pr => notmem (Nat.mem_primesLE.mpr ⟨pr,prime⟩),le,prime⟩
  rw [lhs]
  refine ⟨sum_nonneg (fun p h => mul_nonneg (excess_nonneg k (range p h).2.2) (log_natCast_nonneg p)),?_⟩
  calc
    _ ≤ ∑ p∈S,floorGap k p*log (k+1:ℕ) := by
      apply sum_le_sum
      intro p h
      obtain ⟨gt,le,pp⟩ := range p h
      have high := sq.trans_le (Nat.pow_le_pow_left (show r ≤ p-1 by omega) 2)
      exact mul_le_mul (excess_le_gap pp high) (log_le_log (Nat.cast_pos.mpr pp.pos) (by exact_mod_cast le))
        (log_natCast_nonneg _) (floorGap_nonneg k pp.one_lt)
    _ ≤ ∑ p∈Ioc r (k+1),floorGap k p*log (k+1:ℕ) :=
      sum_le_sum_of_subset_of_nonneg (fun p h => mem_Ioc.mpr ⟨(range p h).1,(range p h).2.1⟩)
        (fun p hp _ => mul_nonneg (floorGap_nonneg k (by have := (mem_Ioc.mp hp).1;omega)) (log_natCast_nonneg _))
    _ ≤ _ := by
      rw [←sum_mul,floorGap_sum k r _ rk,Nat.div_eq_of_lt (Nat.lt_succ_self k),Nat.cast_zero,sub_zero]

#print axioms log_excessFactor
#print axioms small_prime_error
#print axioms large_prime_error
end
end CunninghamChain.PairedFixedDivisor
