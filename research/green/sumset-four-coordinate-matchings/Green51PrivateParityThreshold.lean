import Green51PrivateParityRank
import Green51DensityRankTransfer
import Green51NearTightPrivateStars

/-! # The exact near-half Green 51 dimension through the four-coordinate matching range -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51MatchingParityExtremum
open Green51Hyperplane Filter Real

private theorem rank_law : Green51RankDensity.RankBound 102 245 154 :=
  fun n g hg h D odd => rank_four D g hg (by simpa [𝔽₂,𝔽] using h) odd

theorem kernel_above (s n : ℕ) (rank : 102*n+245<154*(2*(s+1)+1))
    (A : Finset (𝔽₂ n)) (large : threshold (2*s)<(A.dens:ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x∈f.ker, x∈A+A :=
  Green51RankDensity.kernel_above rank_law s n rank A large

theorem exact_interval (s n : ℕ) (hn : 2≤ n) (rank : 102*n+245<154*(2*(s+1)+1))
    {α : ℝ} (low : threshold (2*s)<α) (high : α≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α=n-2 :=
  Green51RankDensity.exact_interval rank_law s n hn rank low high

theorem fixed_coefficient {c : ℝ} (hc : 0< c) (low : 1<2*π*c^2) (high : 2*π*c^2<77/51) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1/2-c/√(n:ℝ))=n-2 :=
  Green51RankDensity.fixed_coefficient rank_law (by decide) (by decide) hc low (by linarith)

theorem beyond_star_range :
    409/271<(80/53:ℝ) ∧
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1/2-√((80/53)/(2*π))/√(n:ℝ))=n-2 := by
  refine ⟨by norm_num,?_⟩
  have pos : 0<(80/53:ℝ)/(2*π) := by positivity
  apply fixed_coefficient (Real.sqrt_pos.mpr pos)
  · rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
    norm_num
  · rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
    norm_num

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.kernel_above
#print axioms Green51MatchingParityExtremum.exact_interval
#print axioms Green51MatchingParityExtremum.fixed_coefficient
#print axioms Green51MatchingParityExtremum.beyond_star_range
