import HosoyaCompleteHalfOrderTest
import HosoyaOrderResidueEvaluation

/-! Numerical applications using proper divisors of the designated half-index factors. -/
namespace Arxiv.«2211.10788».HalfIndexOrder

private theorem upper_inputs : value true 47=238663270054423392193 ∧
    (halfIndexFactors true 48).2=4807526976 := by
  rw [value_factored]
  simp only [halfIndexFactors,Nat.fib_eq_fastFib]
  decide +kernel

/-- The half-index Fibonacci number is 4807526976. The witness needs only its half. -/
theorem upper_96_prime : (lucasFibonacciSum 96).Prime := by
  change (value true 47).Prime
  obtain ⟨v,r⟩ := upper_inputs
  apply (certified_partial_factor true 47 2403763488 2 (by rw [r]) (by decide) (by decide)).mpr
  rw [v]
  apply certificate_of_residues (a:=28774094164090064852) (by decide) (by decide +kernel)
  decide +kernel

private theorem lower_inputs : value false 32=66165989928299 ∧
    (halfIndexFactors false 33).2=3524578 := by
  rw [value_factored]
  simp only [halfIndexFactors,Nat.fib_eq_fastFib]
  decide +kernel

/-- This is the lower neighbor at index 66, represented upstream in the notebook with offset two. -/
theorem lower_66_prime : (lowerNeighborAtAddTwo 64).Prime := by
  change (value false 32).Prime
  obtain ⟨v,r⟩ := lower_inputs
  apply (certified_partial_factor false 32 1762289 2 (by rw [r]) (by decide) (by decide)).mpr
  rw [v]
  apply certificate_of_residues (a:=64558183767023) (by decide) (by decide +kernel)
  decide +kernel

#print axioms upper_96_prime
#print axioms lower_66_prime
end Arxiv.«2211.10788».HalfIndexOrder
