import Mathlib

/-! # An explicit elementary power bound for the divisor function -/

open Finset

namespace Green61DivisorPowerEnvelope

theorem exponent (r e : ℕ) (rp : 0 < r) : (e+1)^r ≤ r^r * 2^e := by
  have h : e+1 ≤ r*(e/r+1) := by
    have a := Nat.mod_lt e rp
    have b := Nat.mod_add_div e r
    rw [Nat.mul_add,Nat.mul_one]
    omega
  calc
    (e+1)^r ≤ (r*(e/r+1))^r := Nat.pow_le_pow_left h _
    _ = r^r*(e/r+1)^r := Nat.mul_pow ..
    _ ≤ r^r*(2^(e/r))^r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self : e/r < 2^(e/r)) _)
    _ ≤ r^r*2^e := by
      rw [←pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e r))

theorem prime_factor (r p e : ℕ) (rp : 0 < r) (pp : p.Prime) :
    (e+1)^r ≤ (if p < 2^r then r^r else 1)*p^e := by
  by_cases h : p < 2^r
  · rw [if_pos h]
    exact (exponent r e rp).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left pp.two_le _))
  · rw [if_neg h,one_mul]
    calc
      (e+1)^r ≤ (2^e)^r := Nat.pow_le_pow_left (Nat.lt_two_pow_self : e < 2^e) _
      _ = (2^r)^e := by rw [←pow_mul,←pow_mul,Nat.mul_comm e r]
      _ ≤ p^e := Nat.pow_le_pow_left (Nat.le_of_not_lt h) _

def constant (r : ℕ) := (r^r)^(2^r)

theorem power (r m : ℕ) (rp : 0 < r) (mp : 0 < m) :
    m.divisors.card ^ r ≤ constant r * m := by
  let low := m.primeFactors.filter (fun p => p < 2^r)
  have incl : low ⊆ range (2^r) := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have small : (∏ p ∈ m.primeFactors, if p < 2^r then r^r else 1) ≤ constant r := by
    rw [←prod_filter]
    change (∏ _ ∈ low, r^r) ≤ _
    simp only [prod_const,constant]
    apply Nat.pow_le_pow_right (Nat.pow_pos rp)
    simpa only [card_range] using card_le_card incl
  rw [Nat.card_divisors mp.ne',←prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, ((if p<2^r then r^r else 1)*p^(m.factorization p)) := by
      apply prod_le_prod
      · intros; omega
      · intro p hp
        exact prime_factor r p _ rp (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ m.primeFactors, if p < 2^r then r^r else 1) * m := by rw [prod_mul_distrib,←Nat.prod_primeFactors_pow_factorization mp.ne']
    _ ≤ _ := Nat.mul_le_mul_right _ small

#print axioms exponent
#print axioms prime_factor
#print axioms power

end Green61DivisorPowerEnvelope
