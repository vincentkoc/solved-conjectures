import Green51ForbiddenWeightPairs

/-! # The sharp binomial bound for a radial family avoiding an even Hamming distance -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset
open scoped Classical BigOperators

theorem range_parts {n s : ℕ} {S : Finset ℕ} (inside : S ⊆ range (n + 1)) (fit : 2 * s ≤ n)
    (avoid : Avoids n (2 * s) S) : S = lowTail s S ∪ (highTail n s S).image (n - ·) := by
  ext i
  constructor
  · intro hi
    have bound := mem_range.mp (inside hi)
    by_cases lo : i < s
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr lo,hi⟩)
    · have off := self_excluded avoid hi (by omega)
      have eq : n - (n - i) = i := by omega
      exact mem_union_right _ (mem_image.mpr ⟨n - i,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa only [eq] using hi⟩,eq⟩)
  · intro mem
    rcases mem_union.mp mem with l|r
    · exact (mem_filter.mp l).2
    · obtain ⟨j,h,rfl⟩ := mem_image.mp r
      exact (mem_filter.mp h).2

theorem weight_parts {n s : ℕ} {S : Finset ℕ} (inside : S ⊆ range (n + 1)) (fit : 2 * s ≤ n)
    (avoid : Avoids n (2 * s) S) :
    totalWeight (n.choose ·) S = totalWeight (n.choose ·) (lowTail s S) + totalWeight (n.choose ·) (highTail n s S) := by
  let L := lowTail s S
  let H := highTail n s S
  have cap {j} (h : j ∈ H) : j < s := mem_range.mp (mem_filter.mp h).1
  have dis : Disjoint L (H.image (n - ·)) := by
    apply disjoint_left.mpr
    intro i l r
    have top := mem_range.mp (mem_filter.mp l).1
    obtain ⟨j,h,eq⟩ := mem_image.mp r
    have := cap h
    omega
  have inj : Set.InjOn (n - ·) H := by
    intro i hi j hj same
    have := cap hi
    have := cap hj
    change n - i = n - j at same
    omega
  unfold totalWeight
  conv_lhs => rw [range_parts inside fit avoid]
  rw [sum_union dis,sum_image (fun _ h _ h' eq => inj h h' eq)]
  congr 1
  apply sum_congr rfl
  intro j h
  exact Nat.choose_symm (show j ≤ n by have := cap h; omega)

theorem lower_indices {s t : ℕ} {i : ℕ} (h : i < min s (t + 1 - s)) :
    i < s ∧ i + s ≤ t := by omega

theorem binomial_monotone (n i j : ℕ) (le : i ≤ j) (cap : j ≤ n/2) : n.choose i ≤ n.choose j := by
  induction le with
  | refl => rfl
  | step prev ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem even_bound {m s : ℕ} {S : Finset ℕ} (sm : s ≤ m) (inside : S ⊆ range (2 * m + 1))
    (avoid : Avoids (2 * m) (2 * s) S) :
    totalWeight ((2 * m).choose ·) S ≤ ballSum (2 * m) s + ballSum (2 * m) (min s (2 * m + 1 - 3 * s)) := by
  have h := upper_inputs sm avoid
  rw [weight_parts inside (by omega) avoid]
  unfold ballSum
  rw [show 2 * m + 1 - 3 * s = 2 * (m - s) + 1 - s by omega]
  exact folded_upper _ _ _ (filter_subset ..) (filter_subset ..) h.1 h.2
    (fun i _ j hj le => binomial_monotone _ i j le (by omega))

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.range_parts
#print axioms Green51SymmetricLayers.weight_parts
#print axioms Green51SymmetricLayers.lower_indices
#print axioms Green51SymmetricLayers.binomial_monotone
#print axioms Green51SymmetricLayers.even_bound
