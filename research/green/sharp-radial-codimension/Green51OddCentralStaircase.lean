import Green51TerminalLayerPair
import Green51ParallelFlatExtension
import Green51RadialSumsets

/-! # The extra affine dimension above the odd-dimensional Hamming ball threshold -/

open scoped Pointwise

namespace Green51RadialBoundary

open Finset Green53ParityThreshold Green50Sharp Green51SymmetricLayers
open scoped Pointwise Classical

theorem next_even_or_pair {n s u : ℕ} (shape : n = 2 * (s + 1) + (2 * u + 1)) (big : 8 * (u + 2)^2 ≤ n)
    (space : 3 * u + 3 ≤ s) {A : Finset (𝔽₂ n)} (inv : PermutationInvariant A)
    (mass : ballSum n (s + 1) < A.card) :
    (∀ z : 𝔽₂ n, (supp z).card = 2 * (s + 1) → z ∈ A + A) ∨
    (∀ z : 𝔽₂ n, 2 ∣ (n - (supp z).card) → n - (supp z).card ≤ 2 * s → z ∈ A + A) := by
  by_cases yes : ∀ z : 𝔽₂ n, (supp z).card = 2 * (s + 1) → z ∈ A + A
  · exact Or.inl yes
  · push_neg at yes
    obtain ⟨y,wy,miss⟩ := yes
    let S := weights A
    have eq : radial n S = A := radial_weights ((invariant_iff A).mp inv)
    have absent : Avoids n (2 * (s + 1)) S := by
      rw [← wy,← missing_iff,eq]
      exact miss
    have sz : totalWeight n.choose S = A.card := by rw [← radial_card,eq]
    have pair := terminal_pair shape big space (weights_inside A) absent (mass.trans_eq sz.symm)
    right
    intro z even le
    obtain ⟨j,hj⟩ := even
    have small : j ≤ s := by omega
    have arc : Feasible n (2 * j) s s := ⟨j,j,s - j,by omega,by omega,by omega,by omega⟩
    have b : (supp z).card ≤ n := by simpa using card_le_univ (supp z)
    have wz : n - 2 * j = (supp z).card := by omega
    have ok := complement_pair arc
    rw [wz] at ok
    rw [← eq,sum_iff_compatible]
    exact ⟨s,pair.1,n - s,pair.2,ok⟩

theorem odd_ball_rank {m s u : ℕ} (shape : 2 * m + 1 = 2 * (s + 1) + (2 * u + 1))
    (big : 8 * (u + 2)^2 ≤ 2 * m + 1) (space : 3 * u + 3 ≤ s) {A : Finset (𝔽₂ (2 * m + 1))}
    (inv : PermutationInvariant A) (mass : ballSum (2 * m + 1) (s + 1) < A.card) :
    2 * s + 1 ≤ maxCosetDim F (𝔽₂ (2 * m + 1)) (↑(A + A) : Set (𝔽₂ (2 * m + 1))) := by
  have c : evenCapacity (2 * m) s = ballSum (2 * m) s := by
    rw [evenCapacity,show 2 * m + 1 - 3 * s = 0 by omega]; simp [ballSum,totalWeight]
  have large : 2 * evenCapacity (2 * m) s < A.card := by
    rw [c]
    rw [pascal_ball,ball_succ] at mass
    omega
  have low := odd_layer_forced (s:=s) (by omega : s ≤ m) inv large
  rcases next_even_or_pair shape big space inv mass with h|h
  · apply (show 2 * s + 1 ≤ 2 * (s + 1) by omega).trans
    apply even_core_flat (by omega)
    intro z even small
    by_cases fit : (supp z).card ≤ 2 * s
    · exact low z even fit
    · exact h z (by omega)
  · exact paired_core_flat (by omega) (by omega) (by omega) _ low h

end Green51RadialBoundary

#print axioms Green51RadialBoundary.next_even_or_pair
#print axioms Green51RadialBoundary.odd_ball_rank
