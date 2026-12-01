import SolitaryPrimePowerEvents

/-! The finite Euler product equality in the original divisor-sum equation. -/
open Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

theorem local_factor (n p : ℕ) (hp : p ∈ n.primeFactors) :
    (localSum n p : ℚ)*(1-(p : ℚ)⁻¹) =
      (p : ℚ)^(n.factorization p)*(1-(powerEvent n p : ℚ)⁻¹) := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have rel : (localSum n p : ℚ)*((p : ℚ)-1)=(p : ℚ)^(n.factorization p+1)-1 := by
    unfold localSum
    push_cast
    exact geom_sum_mul _ _
  have nz : (p : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
  have castEvent : (powerEvent n p : ℚ)=(p : ℚ)^(n.factorization p+1) := by
    unfold powerEvent
    norm_cast
  rw [castEvent,pow_succ]
  rw [pow_succ] at rel
  field_simp
  linear_combination rel

theorem euler_join {n A B : ℕ} (hn : n ≠ 0) (eq : A*n=B*σ 1 n) :
    (A : ℚ)*tailProduct n.primeFactors=(B : ℚ)*tailProduct (n.primeFactors.image (powerEvent n)) := by
  have sigma : σ 1 n=∏ p ∈ n.primeFactors,localSum n p := by
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors hn]
    rfl
  have sf : ∏ p ∈ n.primeFactors,(localSum n p : ℚ)=(σ 1 n : ℚ) := by exact_mod_cast sigma.symm
  have prodN : ∏ p ∈ n.primeFactors,(p : ℚ)^n.factorization p=(n : ℚ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  have combine : (σ 1 n : ℚ)*tailProduct n.primeFactors=(n : ℚ)*tailProduct (n.primeFactors.image (powerEvent n)) := by
    unfold tailProduct
    rw [← sf,← prodN,prod_image (event_inj n),← prod_mul_distrib,← prod_mul_distrib]
    exact prod_congr rfl (local_factor n)
  have rat : (A : ℚ)*n=(B : ℚ)*(σ 1 n : ℚ) := by exact_mod_cast eq
  apply mul_left_cancel₀ (show (n : ℚ) ≠ 0 by exact_mod_cast hn)
  linear_combination tailProduct n.primeFactors*rat+(B : ℚ)*combine

#print axioms SolitaryNumber.ClubHeight.euler_join
end SolitaryNumber.ClubHeight
