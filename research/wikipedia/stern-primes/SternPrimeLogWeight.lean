import Mathlib

/-! # A finite logarithmically weighted prime bound from the factorial -/

open Finset Real
namespace SternPrime.QuadraticSieve

private theorem factorial_weight {N p : ℕ} (hp : p.Prime) (hn : p≤N) :
    N ≤ 2*p*N.factorial.factorization p := by
  have divFac : N/p ≤ N.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (by omega : Nat.log p N < Nat.log p N+2)]
    simpa only [pow_one] using single_le_sum (s:=Ico 1 (Nat.log p N+2))
      (f:=fun i => N/p^i) (fun i _ => Nat.zero_le _) (show 1∈Ico 1 (Nat.log p N+2) by simp)
  have pos := Nat.div_pos hn hp.pos
  have prod := Nat.mul_le_mul_left p pos
  have num := Nat.mod_add_div N p
  have rem := Nat.mod_lt N hp.pos
  have h := Nat.mul_le_mul_left (2*p) divFac
  nlinarith only [h,prod,num,rem]

theorem prime_log_weight (N : ℕ) (hn : 0<N) :
    ∑ p ∈ N.primesBelow, log (p:ℝ)/p ≤ 2*log N := by
  let v (p : ℕ) := N.factorial.factorization p
  have prod : (∏ p ∈ N.factorial.primeFactors, p^v p) = N.factorial :=
    Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
  have rprod : (∏ p ∈ N.factorial.primeFactors, (p:ℝ)^v p) = N.factorial := by exact_mod_cast prod
  have ne (p : ℕ) (h : p ∈ N.factorial.primeFactors) : (p:ℝ)^v p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors h).ne_zero)
  have logs := congrArg log rprod
  rw [log_prod ne] at logs
  simp only [log_pow] at logs
  have incl : N.primesBelow ⊆ N.factorial.primeFactors := by
    intro p h
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp h
    exact Nat.mem_primeFactors.mpr ⟨pr,Nat.dvd_factorial pr.pos lt.le,Nat.factorial_ne_zero _⟩
  have small : (∑ p ∈ N.primesBelow, (v p:ℝ)*log p) ≤ log N.factorial := by
    rw [← logs]
    apply sum_le_sum_of_subset_of_nonneg incl
    intro p _ _
    exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
  have each (p : ℕ) (h : p ∈ N.primesBelow) : (N:ℝ)*(log p/p) ≤ 2*((v p:ℝ)*log p) := by
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp h
    have rate : (N:ℝ) ≤ 2*(p:ℝ)*(v p:ℝ) := by exact_mod_cast factorial_weight pr lt.le
    rw [← mul_div_assoc,div_le_iff₀ (by exact_mod_cast pr.pos : (0:ℝ)<p)]
    nlinarith only [mul_le_mul_of_nonneg_right rate (log_natCast_nonneg p)]
  have sum := sum_le_sum each
  rw [← mul_sum,← mul_sum] at sum
  have fact := log_le_log (by exact_mod_cast Nat.factorial_pos N : (0:ℝ)<N.factorial)
    (show (N.factorial:ℝ) ≤ (N:ℝ)^N by exact_mod_cast N.factorial_le_pow)
  rw [log_pow] at fact
  apply le_of_mul_le_mul_left (a:=(N:ℝ)) _ (by exact_mod_cast hn)
  linarith only [sum,small,fact]

end SternPrime.QuadraticSieve

#print axioms SternPrime.QuadraticSieve.prime_log_weight
