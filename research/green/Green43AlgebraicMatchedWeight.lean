import Green43AlgebraicSieveCapacity

/-! # A lower bound from any fitted portion of the prime weight -/

namespace Green43AlgebraicMatchedWeight

open Finset Polynomial Green43 Green43AlgebraicSieveCapacity Real
open scoped Classical

theorem weighted_lower (N : ℕ) (a : ℕ → ℤ) (lo hi : ℝ) (F : ℤ[X]) (nz : F ≠ 0)
    (S : Finset ℕ) (within : ∀ p ∈ S, p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    (fit : ∀ p ∈ S, (p : ℤ) ∣ F.eval (a p))
    (room : ∀ p ∈ S, 2 * (F.natDegree + 1 : ℝ) * p ≤ N)
    {L : ℝ} (hL : 0 ≤ L) (height : ∀ n ∈ Icc (1 : ℤ) N, F.eval n ≠ 0 →
      log (F.eval n).natAbs ≤ L) :
    (N : ℝ) / 2 * (∑ p ∈ S, log p / p) ≤ sievedCard N a lo hi * L := by
  apply le_trans _ (capacity N a lo hi F nz S within fit hL height)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro p hp
  have pr := (within p hp).1
  have pp : 0 < (p : ℝ) := by exact_mod_cast pr.pos
  have rem := (le_div_iff₀ pp).mpr (room p hp)
  have logp : 0 ≤ log (p:ℝ) := log_nonneg (by exact_mod_cast pr.one_le)
  calc
    _ = (N / p / 2 : ℝ) * log p := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) logp

theorem density (N : ℕ) (hN : 1 < N) (a : ℕ → ℤ) (lo hi : ℝ) (F : ℤ[X]) (nz : F ≠ 0)
    (S : Finset ℕ) (within : ∀ p ∈ S, p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) < hi)
    (fit : ∀ p ∈ S, (p : ℤ) ∣ F.eval (a p))
    (room : ∀ p ∈ S, 2 * (F.natDegree + 1 : ℝ) * p ≤ N)
    {D κ : ℝ} (hD : 0 < D) (height : ∀ n ∈ Icc (1 : ℤ) N, F.eval n ≠ 0 →
      log (F.eval n).natAbs ≤ D * log N)
    (mass : κ * log N ≤ ∑ p ∈ S, log p / p) :
    κ / (2*D) * N ≤ sievedCard N a lo hi := by
  have lpos : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have cap := weighted_lower N a lo hi F nz S within fit room (mul_pos hD lpos).le height
  have both := (mul_le_mul_of_nonneg_left mass (show 0 ≤ (N : ℝ)/2 by positivity)).trans cap
  have remove : (N:ℝ)/2*κ ≤ sievedCard N a lo hi*D :=
    (mul_le_mul_iff_left₀ lpos).mp (by linarith)
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
  linarith

end Green43AlgebraicMatchedWeight

#print axioms Green43AlgebraicMatchedWeight.weighted_lower
#print axioms Green43AlgebraicMatchedWeight.density
