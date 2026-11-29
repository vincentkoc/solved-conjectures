import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! An elementary divisor bound with explicit dependence on the power. -/

namespace CunninghamChain.JonesOrderSparsity
open Finset

private theorem prime_power_bound {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (a : ℕ) :
    (a + 1)^k ≤ (if p < 2^k then k^k else 1) * p^a := by
  by_cases h : p < 2^k
  · rw [if_pos h]
    have hsize : a+1 ≤ k * 2^(a/k) := (Nat.lt_mul_div_succ a hk).trans_le
      (Nat.mul_le_mul_left k (Nat.lt_two_pow_self (n:=a/k)))
    calc
      (a+1)^k ≤ (k*2^(a/k))^k := Nat.pow_le_pow_left hsize k
      _ = k^k * 2^(a/k*k) := by rw [mul_pow, pow_mul]
      _ ≤ k^k * p^a := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide)
        (Nat.div_mul_le_self a k)).trans (Nat.pow_le_pow_left hp.two_le a))
  · rw [if_neg h,one_mul]
    calc
      (a+1)^k ≤ (2^a)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
      _ = (2^k)^a := by rw [←pow_mul,←pow_mul,Nat.mul_comm a k]
      _ ≤ p^a := Nat.pow_le_pow_left (by omega) a

/-- A uniform elementary bound with an explicit constant, valid for every positive power. -/
theorem divisors_pow_bound {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    n.divisors.card^k ≤ (k^k)^(2^k)*n := by
  classical
  let G (a : ℕ) := a.primeFactors.filter (· < 2^k)
  have aux (a : ℕ) (ha : 0 < a) : a.divisors.card^k ≤ (k^k)^(G a).card*a := by
    induction a using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [G]
    | prime_pow p e hp he =>
      rw [Nat.divisors_prime_pow hp, card_map, card_range]
      have h := prime_power_bound hk hp e
      simp only [G,Nat.primeFactors_prime_pow he.ne' hp]
      by_cases hl : p < 2^k <;> simpa [hl,Finset.filter_singleton] using h
    | coprime a b ha hb hab ia ib =>
      have union : G (a*b)=G a∪G b := by
        simp [G,Nat.primeFactors_mul (by omega : a≠0) (by omega : b≠0),filter_union]
      have dis : Disjoint (G a) (G b) := hab.disjoint_primeFactors.mono (filter_subset ..) (filter_subset ..)
      rw [hab.card_divisors_mul,mul_pow,union,card_union_of_disjoint dis,pow_add]
      exact (Nat.mul_le_mul (ia (by omega)) (ib (by omega))).trans_eq (by ring)
  apply (aux n hn).trans
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right (Nat.pow_pos hk)
  rw [←card_range (2^k)]
  apply card_le_card
  exact fun p hp => mem_range.mpr (mem_filter.mp hp).2

private theorem constant_bound (k : ℕ) : (k^k)^(2^k) ≤ 2^(2^(3*k)) := by
  have h : k ≤ 2^k := Nat.lt_two_pow_self.le
  calc
    (k^k)^(2^k) ≤ ((2^k)^k)^(2^k) := Nat.pow_le_pow_left (Nat.pow_le_pow_left h k) _
    _ = 2^(k*k*2^k) := by rw [pow_mul,pow_mul]
    _ ≤ 2^(2^(3*k)) := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        k*k*2^k ≤ 2^k*2^k*2^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)
        _ = 2^(3*k) := by rw [←pow_add,←pow_add]; congr 1; omega

/-- The divisor count for every integer up to N^B is at most the Kth root of N
once N exceeds an explicit double exponential in K(B+1). -/
theorem divisors_pow_le {N B K n : ℕ} (hK : 0 < K) (hn : 0 < n) (hsize : n ≤ N^B)
    (hN : 2^(2^(3*(K*(B+1)))) ≤ N) : n.divisors.card^K ≤ N := by
  let k := K*(B+1)
  have hk : 0 < k := Nat.mul_pos hK (by omega)
  apply (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero B)).mp
  rw [←pow_mul]
  calc
    n.divisors.card^k ≤ (k^k)^(2^k)*n := divisors_pow_bound hn hk
    _ ≤ N*N^B := Nat.mul_le_mul ((constant_bound k).trans hN) hsize
    _ = N^(B+1) := by rw [pow_succ,Nat.mul_comm]

#print axioms divisors_pow_bound
#print axioms divisors_pow_le
end CunninghamChain.JonesOrderSparsity
