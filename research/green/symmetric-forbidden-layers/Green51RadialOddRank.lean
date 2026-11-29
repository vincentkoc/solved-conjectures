import Green51SymmetricBallStaircase

/-! # Even-weight flats in odd-dimensional radial doubles -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green53ParityThreshold Green50Sharp
open scoped Pointwise Classical

theorem odd_layer_forced {m s : ℕ} (sm : s ≤ m) {A : Finset (𝔽₂ (2*m+1))}
    (inv : PermutationInvariant A) (large : 2*evenCapacity (2*m) s < A.card) (z : 𝔽₂ (2*m+1))
    (even : 2 ∣ (supp z).card) (small : (supp z).card ≤ 2*s) : z ∈ A+A := by
  obtain ⟨t,ht⟩ := even
  have ts : t ≤ s := by omega
  by_contra miss
  have cap := (odd_direction_capacity m t (ts.trans sm) z ht).2
    (show A.card ∈ missingSizes z from ⟨A,inv,miss,rfl⟩)
  have tail := ball_mono (2*m) (show min (t-1) (2*m+1-3*t) ≤ min t (2*m+1-3*t) by omega)
  have rise := capacity_mono (n:=2*m) ts (by omega)
  unfold evenCapacity at rise large
  omega

theorem odd_symmetric_rank {m s : ℕ} (sm : s ≤ m) {A : Finset (𝔽₂ (2*m+1))}
    (inv : PermutationInvariant A) (large : 2*evenCapacity (2*m) s < A.card) :
    2*s ≤ maxCosetDim F (𝔽₂ (2*m+1)) (↑(A+A) : Set (𝔽₂ (2*m+1))) :=
  even_core_flat (by omega) _ (odd_layer_forced sm inv large)

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.odd_layer_forced
#print axioms Green51SymmetricLayers.odd_symmetric_rank
