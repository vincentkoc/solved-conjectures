import EllipticPrimitiveFactorCount

/-! Exponential amplification from the index's distinct prime divisors. -/

open Finset Filter

namespace EllipticDivisibilitySequence.PrimitiveFactorCount

theorem squarefree_divisor_count (n : ℕ) (hn : n ≠ 0) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors hn]
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ _ := by
      apply prod_le_prod'
      intro p hp
      have ht := Nat.mem_primeFactors.mp hp
      have hv := ht.1.factorization_pos_of_dvd hn ht.2.1
      omega

/-- The exact primitive-divisor conclusion in the pinned Silverman declaration gives one
fixed loss for all positive indices of the original sequence. -/
theorem original_factor_bound {W : ℤ → ℤ} (hW : IsNonsingularEDS W)
    (hzero : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (hprimitive : ∀ᶠ d : ℕ in atTop, HasPrimitivePrimeDivisor W d) :
    ∃ B : ℕ, ∀ n : ℕ, 0 < n →
      2 ^ n.primeFactors.card ≤ (W n).natAbs.primeFactors.card + B := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp hprimitive
  exact ⟨B, fun n hn => (squarefree_divisor_count n hn.ne').trans
    (divisor_count W hW.1.2 hB n (hzero n (by exact_mod_cast hn.ne')))⟩

#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.squarefree_divisor_count
#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.original_factor_bound

end EllipticDivisibilitySequence.PrimitiveFactorCount
