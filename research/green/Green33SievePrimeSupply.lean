import Green33SievePeriodic
import Green33PrimeDensitySieve

/-! A sparse period in the progression one modulo 840. -/
namespace Green33OrderSieve
open Finset

/-- The reduced residue proportion for a finite product of primes in the
single splitting progression 1 modulo 840 tends arbitrarily close to zero. -/
theorem sparse_period {δ:ℝ} (pos:0<δ) :
    ∃ S:Finset ℕ,(∀ p∈S,eligible p) ∧ ((period S).totient:ℝ)≤δ*period S := by
  exact sparse_period_modulus 840 pos

#print axioms sparse_period
end Green33OrderSieve
