import Green51SixPointRank
import Green51DensityRankTransfer

/-! # Exact codimension two past the three-halves coefficient -/

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51SixBlocks
open Green51Hyperplane Filter Real

private theorem rank_law : Green51RankDensity.RankBound 86430 205274 129646 :=
  fun n g hg h D odd => rank_four D g hg (by simpa [𝔽₂, 𝔽] using h) odd

theorem kernel_above (s n : ℕ) (rank : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1))
    (A : Finset (𝔽₂ n)) (large : threshold (2 * s) < (A.dens : ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x ∈ f.ker, x ∈ A + A :=
  Green51RankDensity.kernel_above rank_law s n rank A large

theorem exact_interval (s n : ℕ) (hn : 2 ≤ n) (rank : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1))
    {α : ℝ} (lower : threshold (2 * s) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 :=
  Green51RankDensity.exact_interval rank_law s n hn rank lower upper

theorem shifted_value {s n : ℕ} (rank : 86430 * n + 205274 < 129646 * (2 * (s + 1) + 1)) (hn : 2 ≤ n) {x : ℝ}
    (low : 2 * (s : ℝ) + 1 ≤ x) (high : x ≤ 2 * ((n / 2 : ℕ) : ℝ)) :
    Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √x) = n - 2 :=
  Green51RankDensity.shifted_value rank_law rank hn low high

theorem fractional_shift {b : ℝ} (low : 86430 / 129646 < b) (high : b < 1) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √(b * n)) = n - 2 :=
  Green51RankDensity.fractional_shift rank_law (by decide) low high

theorem fixed_coefficient {c : ℝ} (hc : 0 < c) (lower : 1 < 2 * π * c^2) (upper : 2 * π * c^2 < 129646 / 86430) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 :=
  Green51RankDensity.fixed_coefficient rank_law (by decide) (by decide) hc lower upper

/-- A specific coefficient strictly beyond the closed three-halves rank bound. -/
theorem beyond_three_halves :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n
      (1 / 2 - √((3 / 2 + 1 / 100000) / (2 * π)) / √(n : ℝ)) = n - 2 := by
  have pos : 0 < (3 / 2 + 1 / 100000) / (2 * π) := by positivity
  apply fixed_coefficient (Real.sqrt_pos.mpr pos)
  · rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
    norm_num
  · rw [Real.sq_sqrt pos.le, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
    norm_num

theorem dimension_262144 {α : ℝ} (lower : Green51Hyperplane.threshold 174760 < α)
    (upper : α ≤ Green51Hyperplane.threshold 262144) : Green51.guaranteedMaxCosetDim 262144 α = 262142 :=
  exact_interval 87380 262144 (by decide) (by decide) lower upper

end Green51SixBlocks
#print axioms Green51SixBlocks.kernel_above
#print axioms Green51SixBlocks.exact_interval
#print axioms Green51SixBlocks.shifted_value
#print axioms Green51SixBlocks.fractional_shift
#print axioms Green51SixBlocks.fixed_coefficient
#print axioms Green51SixBlocks.beyond_three_halves
#print axioms Green51SixBlocks.dimension_262144
