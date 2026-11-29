import Green51RadialDistanceCapacity
import Green51EvenWeightFlats
import Green51MonotoneDistanceCapacity

/-! # A sharp staircase for affine flats in radial doubles near half density -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green53ParityThreshold Green50Sharp
open scoped Pointwise Classical

theorem even_layer_forced {m s : ℕ} (sm : s ≤ m) {A : Finset (𝔽₂ (2*m))}
    (inv : PermutationInvariant A) (large : evenCapacity (2*m) s < A.card) (z : 𝔽₂ (2*m))
    (even : 2 ∣ (supp z).card) (small : (supp z).card ≤ 2*s) : z ∈ A+A := by
  obtain ⟨t,ht⟩ := even
  have ts : t ≤ s := by omega
  by_contra miss
  have cap := (even_direction_capacity m t (ts.trans sm) z ht).2
    (show A.card ∈ missingSizes z from ⟨A,inv,miss,rfl⟩)
  exact (not_le_of_gt large) (cap.trans (capacity_mono ts (by omega)))

theorem even_symmetric_rank {m s : ℕ} (room : s < m) {A : Finset (𝔽₂ (2*m))}
    (inv : PermutationInvariant A) (large : evenCapacity (2*m) s < A.card) :
    2*s ≤ maxCosetDim F (𝔽₂ (2*m)) (↑(A+A) : Set (𝔽₂ (2*m))) :=
  even_core_flat (by omega) _ (even_layer_forced (by omega) inv large)

theorem ball_invariant (n s : ℕ) : PermutationInvariant (ball n s) := by
  apply (invariant_iff _).mpr
  intro x y eq
  simp [ball,eq]

theorem radial_staircase {m s k : ℕ} (room : s < m) (threshold : evenCapacity (2*m) s < k)
    (upper : k ≤ ballSum (2*m) (s+1)) :
    IsLeast {u : ℕ | ∃ A : Finset (𝔽₂ (2*m)), PermutationInvariant A ∧ k ≤ A.card ∧
      maxCosetDim F (𝔽₂ (2*m)) (↑(A+A) : Set (𝔽₂ (2*m))) = u} (2*s) := by
  constructor
  · refine ⟨ball (2*m) s,ball_invariant _ _,?_,?_⟩
    · simpa only [Green50HammingDensity.ball_count,ballSum,totalWeight] using upper
    · rw [Green51TopLayers.doubled_dimension,min_eq_right (by omega)]
  · rintro _ ⟨A,inv,large,rfl⟩
    exact even_symmetric_rank room inv (threshold.trans_le large)

theorem upper_third_staircase {m s k : ℕ} (room : s < m) (top : 2*m+1 ≤ 3*s)
    (lower : ballSum (2*m) s < k) (upper : k ≤ ballSum (2*m) (s+1)) :
    IsLeast {u : ℕ | ∃ A : Finset (𝔽₂ (2*m)), PermutationInvariant A ∧ k ≤ A.card ∧
      maxCosetDim F (𝔽₂ (2*m)) (↑(A+A) : Set (𝔽₂ (2*m))) = u} (2*s) := by
  apply radial_staircase room _ upper
  simpa [evenCapacity,Nat.sub_eq_zero_of_le top,ballSum,totalWeight] using lower

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.even_layer_forced
#print axioms Green51SymmetricLayers.even_symmetric_rank
#print axioms Green51SymmetricLayers.ball_invariant
#print axioms Green51SymmetricLayers.radial_staircase
#print axioms Green51SymmetricLayers.upper_third_staircase
