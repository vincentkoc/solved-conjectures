import Green51MatchingProbeRank
import Green51DensityRankTransfer

/-! # Codimension two from the combined trial bound -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51MatchingCycleProbes
open Green51Hyperplane Filter Real

private theorem rank_law : Green51RankDensity.RankBound 460 1109 696 :=
  fun n g hg h D odd => rank_bound D g hg (by simpa [𝔽₂,𝔽] using h) odd

theorem kernel_above (s n : ℕ) (rank : 460*n+1109<696*(2*(s+1)+1))
    (A : Finset (𝔽₂ n)) (large : threshold (2*s)<(A.dens:ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x∈f.ker, x∈A+A :=
  Green51RankDensity.kernel_above rank_law s n rank A large

theorem exact_interval (s n : ℕ) (hn : 2≤ n) (rank : 460*n+1109<696*(2*(s+1)+1))
    {α : ℝ} (low : threshold (2*s)<α) (high : α≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α=n-2 :=
  Green51RankDensity.exact_interval rank_law s n hn rank low high

theorem fixed_coefficient {c : ℝ} (hc : 0< c) (low : 1<2*π*c^2) (high : 2*π*c^2<174/115) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1/2-c/√(n:ℝ))=n-2 :=
  Green51RankDensity.fixed_coefficient rank_law (by decide) (by decide) hc low (by linarith)

theorem strict_example :
    879/581<(351/232:ℝ) ∧
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1/2-√((351/232)/(2*π))/√(n:ℝ))=n-2 := by
  refine ⟨by norm_num,?_⟩
  have pos : 0<(351/232:ℝ)/(2*π) := by positivity
  apply fixed_coefficient (Real.sqrt_pos.mpr pos)
  · rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
    norm_num
  · rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
    norm_num

end Green51MatchingCycleProbes

#print axioms Green51MatchingCycleProbes.kernel_above
#print axioms Green51MatchingCycleProbes.exact_interval
#print axioms Green51MatchingCycleProbes.fixed_coefficient
#print axioms Green51MatchingCycleProbes.strict_example
