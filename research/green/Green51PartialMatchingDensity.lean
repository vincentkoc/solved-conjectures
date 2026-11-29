import Green51PartialMatchingRank
import Green51DensityRankTransfer

/-! # Exact coset dimension from partial matchings -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51PartialMatchings
open Green51Hyperplane Filter Real

private theorem rank_law : Green51RankDensity.RankBound 198 473 298 :=
  fun n g hg h D odd => rank_four D g hg (by simpa [𝔽₂, 𝔽] using h) odd

theorem kernel_above (s n : ℕ) (rank : 198 * n + 473 < 298 * (2 * (s + 1) + 1))
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A :=
  Green51RankDensity.kernel_above rank_law s n rank A large

theorem exact_interval (s n : ℕ) (hn : 2 ≤ n) (rank : 198 * n + 473 < 298 * (2 * (s + 1) + 1))
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 :=
  Green51RankDensity.exact_interval rank_law s n hn rank lower upper

theorem shifted_value {s n : ℕ} (rank : 198 * n + 473 < 298 * (2 * (s + 1) + 1)) (hn : 2 ≤ n) {x : ℝ}
    (low : 2 * (s : ℝ) + 1 ≤ x) (high : x ≤ 2 * ((n / 2 : ℕ) : ℝ)) :
    Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √x) = n - 2 :=
  Green51RankDensity.shifted_value rank_law rank hn low high

theorem fractional_shift {b : ℝ} (low : 198 / 298 < b) (high : b < 1) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √(b * n)) = n - 2 :=
  Green51RankDensity.fractional_shift rank_law (by decide) low high

theorem fixed_coefficient {c : ℝ} (hc : 0 < c) (lower : 1 < 2 * π * c^2) (upper : 2 * π * c^2 < 149 / 99) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 :=
  Green51RankDensity.fixed_coefficient rank_law (by decide) (by decide) hc lower (by linarith)

/-- A specific coefficient strictly beyond the previous matching-frequency range. -/
theorem beyond_previous_range :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n
      (1 / 2 - √((3 / 2 + 1 / 200) / (2 * π)) / √(n : ℝ)) = n - 2 := by
  have pos : 0 < (3 / 2 + 1 / 200) / (2 * π) := by positivity
  apply fixed_coefficient (Real.sqrt_pos.mpr pos)
  · rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
    norm_num
  · rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
    norm_num

theorem dimension_4096 {α : ℝ} (lower : Green51Hyperplane.threshold 2722 < α)
    (upper : α ≤ Green51Hyperplane.threshold 4096) : Green51.guaranteedMaxCosetDim 4096 α = 4094 :=
  exact_interval 1361 4096 (by decide) (by decide) lower upper

end Green51PartialMatchings
#print axioms Green51PartialMatchings.kernel_above
#print axioms Green51PartialMatchings.exact_interval
#print axioms Green51PartialMatchings.shifted_value
#print axioms Green51PartialMatchings.fractional_shift
#print axioms Green51PartialMatchings.fixed_coefficient
#print axioms Green51PartialMatchings.beyond_previous_range
#print axioms Green51PartialMatchings.dimension_4096
