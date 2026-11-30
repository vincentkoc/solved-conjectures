import CarmichaelTotientPrimeFactorVariance
import WieferichCutoff

/-! The ordinary reciprocal prime mass at the fourth-root cutoff. -/

open Finset Real
open CarmichaelTotient.LocalMultiplicities (mass hits variance)
open WieferichPrime.BaseDensity (cut cut_bounds cut_mean errorConstant weight_eq)

namespace EllipticDivisibilitySequence.PrimitiveFactorCount

theorem sample_mass {H : ℕ} (hH : 16 ≤ H) :
    log (log H) - errorConstant ≤ mass (cut H).primesLE ∧
      mass (cut H).primesLE ≤ 2 * (log (log H) + errorConstant) := by
  let S := (cut H).primesLE
  have low (p : ℕ) (hp : p ∈ S) :
      WieferichPrime.BaseDensity.weight p ≤ (p : ℝ)⁻¹ := by
    have pr := (Nat.mem_primesLE.mp hp).2
    have h : 0 < (p : ℝ) := by exact_mod_cast pr.pos
    rw [weight_eq pr]
    apply (div_le_iff₀ (sq_pos_of_pos h)).mpr
    field_simp
    linarith
  have high (p : ℕ) (hp : p ∈ S) :
      (p : ℝ)⁻¹ ≤ 2 * WieferichPrime.BaseDensity.weight p := by
    have pr := (Nat.mem_primesLE.mp hp).2
    have ht : 2 ≤ (p : ℝ) := by exact_mod_cast pr.two_le
    have h : 0 < (p : ℝ) := by linarith
    rw [weight_eq pr]
    field_simp
    linarith
  have lower := sum_le_sum low
  have upper := sum_le_sum high
  have hc := abs_le.mp (cut_mean hH)
  rw [← mul_sum] at upper
  change WieferichPrime.BaseDensity.mass S ≤ mass S at lower
  change mass S ≤ 2 * WieferichPrime.BaseDensity.mass S at upper
  change _ ≤ mass S ∧ mass S ≤ _
  dsimp [S] at lower upper ⊢
  constructor <;> linarith

#print axioms EllipticDivisibilitySequence.PrimitiveFactorCount.sample_mass

end EllipticDivisibilitySequence.PrimitiveFactorCount
