import Green51ShiftedCircuitGirth
import Green51DensityRankTransfer
import Green51TriangleRowEquality
import Green51MinimumBoundaryRank

/-! # The five-thirds interval for the affine dimension guaranteed in a binary sumset -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51NearThreshold
open scoped Classical Pointwise
namespace Green51BoundaryRank
open Green51Hyperplane Filter Real

private theorem rank_law : Green51RankDensity.RankBound 3 6 5 :=
  fun n g hg h D odd => rank_four D g hg (by simpa [𝔽₂,𝔽] using h) odd

theorem kernel_above (s n : ℕ) (rank : 3*n+6<5*(2*(s+1)+1))
    (A : Finset (𝔽₂ n)) (large : threshold (2*s)<(A.dens:ℝ)) :
    ∃ f : (𝔽₂ n) →ₗ[F] F × F, ∀ x∈f.ker, x∈A+A :=
  Green51RankDensity.kernel_above rank_law s n rank A large

theorem exact_interval (s n : ℕ) (hn : 2≤ n) (rank : 3*n+6<5*(2*(s+1)+1))
    {α : ℝ} (low : threshold (2*s)<α) (high : α≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α=n-2 :=
  Green51RankDensity.exact_interval rank_law s n hn rank low high

theorem fixed_coefficient {c : ℝ} (hc : 0< c) (low : 1<2*π*c^2) (high : 2*π*c^2<5/3) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1/2-c/√(n:ℝ))=n-2 :=
  Green51RankDensity.fixed_coefficient rank_law (by decide) (by decide) hc low (by linarith)

theorem strict_example :
    11/7<(13/8:ℝ) ∧
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1/2-√((13/8)/(2*π))/√(n:ℝ))=n-2 := by
  refine ⟨by norm_num,?_⟩
  have pos : 0<(13/8:ℝ)/(2*π) := by positivity
  apply fixed_coefficient (Real.sqrt_pos.mpr pos)
  · rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
    norm_num
  · rw [Real.sq_sqrt pos.le,mul_div_cancel₀ _ (by positivity : 2*π≠0)]
    norm_num

end Green51BoundaryRank

#print axioms Green51BoundaryRank.kernel_above
#print axioms Green51BoundaryRank.exact_interval
#print axioms Green51BoundaryRank.fixed_coefficient
#print axioms Green51BoundaryRank.strict_example
