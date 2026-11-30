import FormalConjectures.Wikipedia.FeitThompsonPrimeConjecture
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum

open Finset

namespace FeitThompsonPrimeConjecture.PrimeRows

/-- The cyclotomic quotient occurring on each side of the pinned declaration. -/
def row (base exponent : ℕ) : ℕ := (base ^ exponent - 1) / (base - 1)

theorem row_cast {a n ℓ : ℕ} (ha : 2 ≤ a) :
    (row a n : ZMod ℓ) = ∑ i ∈ range n, (a : ZMod ℓ) ^ i := by
  rw [row, ← Nat.geomSum_eq ha]
  push_cast
  rfl

theorem prime_divisor_test {a n ℓ : ℕ} (ha : 2 ≤ a) (hn : n.Prime) (hℓ : ℓ.Prime) :
    ℓ ∣ row a n ↔
      ((a : ZMod ℓ) = 1 ∧ ℓ = n) ∨ orderOf (a : ZMod ℓ) = n := by
  letI : Fact n.Prime := ⟨hn⟩
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [← ZMod.natCast_eq_zero_iff, row_cast ha]
  by_cases h : (a : ZMod ℓ) = 1
  · simp [h, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hℓ hn,
      Ne.symm hn.ne_one]
  · simp only [h, false_and, false_or, orderOf_eq_prime_iff, ne_eq, not_false_eq_true,
      and_true]
    have hm := geom_sum_mul (a : ZMod ℓ) n
    constructor
    · intro hz
      rw [hz, zero_mul] at hm
      exact sub_eq_zero.mp hm.symm
    · intro he
      rw [he, sub_self] at hm
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr h)

theorem small_factor_certificate {p q ℓ : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hℓ : ℓ.Prime) (hlt : ℓ < q) (hd : ℓ ∣ row q p) :
    ¬ (q ^ p - 1) / (q - 1) ∣ (p ^ q - 1) / (p - 1) := by
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  intro hdiv
  rcases (prime_divisor_test hp.two_le hq hℓ).mp (hd.trans hdiv) with h | h
  · omega
  · have hzero : (p : ZMod ℓ) ≠ 0 := by
      intro hz
      rw [hz, orderOf_zero] at h
      exact hq.ne_zero h.symm
    have hdvd := ZMod.orderOf_dvd_card_sub_one hzero
    rw [h] at hdvd
    exact (Nat.not_dvd_of_pos_of_lt (by have := hℓ.two_le; omega) (by omega)) hdvd

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.row_cast
#print axioms FeitThompsonPrimeConjecture.PrimeRows.prime_divisor_test
#print axioms FeitThompsonPrimeConjecture.PrimeRows.small_factor_certificate
