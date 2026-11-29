import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-! # An explicit uniform bound for the number of moduli dividing a gap -/
namespace Erdos478.ModularDecoding
open Finset
noncomputable section

def divisorFee (k : ℕ) := k.factorial*2^k

private theorem polynomial_exp (e k : ℕ) : (e+1)^k ≤ divisorFee k*2^e := by
  calc
    _ ≤ (e+1).ascFactorial k := Nat.pow_succ_le_ascFactorial ..
    _ = k.factorial*(e+k).choose k := Nat.ascFactorial_eq_factorial_mul_choose ..
    _ ≤ k.factorial*2^(e+k) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow ..)
    _ = _ := by rw [pow_add];unfold divisorFee;ring

/-- A fixed kth power of the divisor function is bounded by an explicit constant times the input. -/
theorem gap_divisor_power (k n : ℕ) (hn : n≠0) :
    n.divisors.card^k≤divisorFee k^(2^k)*n := by
  let B := n.primeFactors
  let fee (p : ℕ) := if p<2^k then divisorFee k else 1
  have each (p : ℕ) (hp : p∈B) :
      (n.factorization p+1)^k≤fee p*p^(n.factorization p) := by
    let e := n.factorization p
    have two : 2≤p := (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases small : p<2^k
    · change (e+1)^k≤(if p<2^k then divisorFee k else 1)*p^e
      rw [if_pos small]
      exact (polynomial_exp e k).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left two _))
    · change (e+1)^k≤(if p<2^k then divisorFee k else 1)*p^e
      rw [if_neg small,one_mul]
      calc
        _ ≤ (2^e)^k := Nat.pow_le_pow_left (show e+1≤2^e from Nat.lt_two_pow_self) k
        _ = (2^k)^e := by rw [←pow_mul,←pow_mul,Nat.mul_comm e k]
        _ ≤ p^e := Nat.pow_le_pow_left (Nat.le_of_not_gt small) _
  have limited : (B.filter fun p => p<2^k).card≤2^k := by
    have subset : (B.filter fun p => p<2^k)⊆range (2^k) := fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card subset
  have total : ∏ p∈B,fee p=divisorFee k^(B.filter (fun p => p<2^k)).card := by
    simp only [fee,←prod_filter,prod_const]
  have positive : 0<divisorFee k := Nat.mul_pos (Nat.factorial_pos _) (by positivity)
  rw [Nat.card_divisors hn,←prod_pow]
  calc
    _ ≤ ∏ p∈B,(fee p*p^n.factorization p) := prod_le_prod' each
    _ = (∏ p∈B,fee p)*n := by rw [prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (total ▸ Nat.pow_le_pow_right positive limited)

#print axioms gap_divisor_power
end
end Erdos478.ModularDecoding
