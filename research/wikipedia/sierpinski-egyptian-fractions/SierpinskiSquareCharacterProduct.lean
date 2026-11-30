import SierpinskiDivisorPairing
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # Character sums over square divisors -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset Nat ArithmeticFunction
open scoped zeta

private def asArithmetic (χ : ℕ →*₀ ℤ) : ArithmeticFunction ℤ := ⟨χ,map_zero χ⟩

/-- The quadratic character bias among divisors of a square has one local factor
for each prime at which the character is positive. -/
theorem square_character_product (χ : ℕ →*₀ ℤ) {A : ℕ} (ha : A ≠ 0)
    (signs : ∀ p ∈ A.primeFactors, χ p=1 ∨ χ p= -1) :
    ∑ d ∈ (A^2).divisors, χ d =
      ∏ p ∈ A.primeFactors, if χ p=1 then (2*A.factorization p+1:ℤ) else 1 := by
  let f := asArithmetic χ
  have fm : f.IsMultiplicative := ⟨map_one χ,fun {_ _} _ ↦ map_mul χ _ _⟩
  let g : ArithmeticFunction ℤ := f * (↑ζ : ArithmeticFunction ℤ)
  have gm : g.IsMultiplicative := fm.mul isMultiplicative_zeta.natCast
  change (∑ d ∈ (A^2).divisors, f d)=_
  rw [← coe_mul_zeta_apply]
  change g (A^2) = _
  rw [gm.multiplicative_factorization _ (pow_ne_zero _ ha)]
  change (∏ p ∈ (A^2).factorization.support, g (p^(A^2).factorization p))=_
  rw [Nat.support_factorization,primeFactors_pow A (by decide : 2 ≠ 0)]
  apply prod_congr rfl
  intro p hp
  have pr := prime_of_mem_primeFactors hp
  unfold g
  rw [coe_mul_zeta_apply,Nat.sum_divisors_prime_pow pr]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
  change (∑ j ∈ range (2*A.factorization p+1), χ (p^j))=_
  simp only [map_pow]
  rcases signs p hp with h|h
  · simp [h]
  · simp [h]

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.square_character_product
