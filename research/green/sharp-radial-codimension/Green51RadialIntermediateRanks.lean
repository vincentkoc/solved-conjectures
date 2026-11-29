import Green51FoldedBallDimension
import Green51OddCentralStaircase

/-! # Both consecutive affine-rank thresholds in odd cubes -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green53ParityThreshold Green50Sharp Green51SymmetricLayers
open scoped Pointwise Classical

theorem low_step {m s k : ℕ} (room : s < m) (near : 2*m+1 ≤ 3*s)
    (lo : 2*ballSum (2*m) s < k) (hi : k ≤ ballSum (2*m+1) (s+1)) :
    IsLeast {v : ℕ | ∃ A : Finset (𝔽₂ (2*m+1)), PermutationInvariant A ∧ k ≤ A.card ∧
      maxCosetDim F (𝔽₂ (2*m+1)) (↑(A+A) : Set (𝔽₂ (2*m+1))) = v} (2*s) := by
  constructor
  · refine ⟨ball (2*m+1) s,ball_invariant _ _,?_,?_⟩
    · simpa only [Green50HammingDensity.ball_count,ballSum,totalWeight] using hi
    · rw [Green51TopLayers.doubled_dimension,min_eq_right (by omega)]
  · rintro _ ⟨A,inv,large,rfl⟩
    apply odd_symmetric_rank (by omega) inv
    have eq : evenCapacity (2*m) s = ballSum (2*m) s := by
      rw [evenCapacity,Nat.sub_eq_zero_of_le near]; simp [ballSum,totalWeight]
    rw [eq]
    exact lo.trans_le large

theorem high_step {m s u k : ℕ} (shape : 2*m+1=2*(s+1)+(2*u+1))
    (big : 8*(u+2)^2 ≤ 2*m+1) (space : 3*u+3 ≤ s)
    (lo : ballSum (2*m+1) (s+1) < k) (hi : k ≤ 2*ballSum (2*m) (s+1)) :
    IsLeast {v : ℕ | ∃ A : Finset (𝔽₂ (2*m+1)), PermutationInvariant A ∧ k ≤ A.card ∧
      maxCosetDim F (𝔽₂ (2*m+1)) (↑(A+A) : Set (𝔽₂ (2*m+1))) = v} (2*s+1) := by
  constructor
  · obtain ⟨A,inv,count,bound⟩ := alternating_family (show s < m by omega)
    have large := hi.trans_eq count.symm
    exact ⟨A,inv,large,le_antisymm bound (odd_ball_rank shape big space inv (lo.trans_le large))⟩
  · rintro _ ⟨A,inv,large,rfl⟩
    exact odd_ball_rank shape big space inv (lo.trans_le large)

end Green51RadialBoundary

#print axioms Green51RadialBoundary.low_step
#print axioms Green51RadialBoundary.high_step
