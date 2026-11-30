import QuasiperfectCarrierCount

/-! # The aggregate count of admissible squares -/

open Finset Nat
open scoped ArithmeticFunction.sigma

namespace QuasiperfectNumbers.DivisorSpacing

/-- The squares produced by admissible cofactors for a chosen set of factors. -/
def cofactorSquares (M : ℕ) (E : Finset ℕ) : Finset ℕ :=
  E.biUnion (fun e ↦ (cofactorSet M e).image (fun f ↦ (e*f)^2))

theorem aggregate_count (M D H T : ℕ) (E : Finset ℕ) (hD : 0 < D) (hE : E ⊆ Icc D H)
    (hτ : ∀ e ∈ E, (σ 1 (e^2)).divisors.card ≤ T) :
    ((cofactorSquares M E).card : ℝ) ≤ T*((M:ℝ)*(2/(D:ℝ)^2) + E.card) := by
  have hc : (cofactorSquares M E).card ≤ ∑ e ∈ E, (cofactorSet M e).card :=
    Finset.card_biUnion_le.trans (sum_le_sum (fun _ _ ↦ card_image_le))
  have ht : ∑ e ∈ E, 1/(e:ℝ)^3 ≤ 2/(D:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ ↦ by positivity)).trans (inverse_cube_tail hD)
  calc
    _ ≤ ∑ e ∈ E, ((cofactorSet M e).card : ℝ) := by exact_mod_cast hc
    _ ≤ ∑ e ∈ E, (((M:ℝ)/e^3+1)*T) := by
      apply sum_le_sum
      intro e he
      apply (cofactor_weight M e (hD.trans_le (mem_Icc.mp (hE he)).1)).trans
      gcongr
      exact_mod_cast hτ e he
    _ = (T:ℝ)*((M:ℝ)*(∑ e ∈ E, 1/(e:ℝ)^3) + E.card) := by
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp; ring
    _ ≤ _ := by gcongr

end QuasiperfectNumbers.DivisorSpacing

#print axioms QuasiperfectNumbers.DivisorSpacing.aggregate_count
