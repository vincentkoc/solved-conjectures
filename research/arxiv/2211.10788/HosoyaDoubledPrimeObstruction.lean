import HosoyaPrimeInputModuli

/-! The all-index missing fraction cannot hold on prime inputs for every
nonconstant polynomial. At 2p the permanently shared factor 2 matters. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Polynomial IndexDivisors

/-- For every odd prime p, the polynomial 2X at p has two distinct
prime factors and at most one is absent from U_(1+3p). -/
theorem doubled_prime_obstruction {p : ℕ} (pp : p.Prime) (odd : p≠2) :
    (2*p).primeFactors.card=2 ∧
      ((2*p).primeFactors.filter fun q => ¬q∣lucasFibonacciSum (1+3*p)).card≤1 := by
  have factors : (2*p).primeFactors = {2,p} := by
    rw [Nat.primeFactors_mul (by decide) pp.ne_zero,Nat.prime_two.primeFactors,pp.primeFactors]
    simp
  have shift : 2∣Nat.fib (3*p) := (by decide : 2∣Nat.fib 3).trans (Nat.fib_dvd _ _ (dvd_mul_right 3 p))
  have even : 2∣lucasFibonacciSum (1+3*p) := (lucasFibonacciSum_dvd_shift_iff shift).mpr (by decide)
  constructor
  · rw [factors]
    simp [odd.symm]
  · rw [factors]
    exact (card_le_card (show ({2,p}:Finset ℕ).filter (fun q => ¬q∣lucasFibonacciSum (1+3*p)) ⊆ {p} by
      intro q h
      obtain ⟨mem,away⟩ := mem_filter.mp h
      rcases mem_insert.mp mem with eq|eq
      · exact (away (eq ▸ even)).elim
      · exact eq)).trans (by simp)

#print axioms doubled_prime_obstruction
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
