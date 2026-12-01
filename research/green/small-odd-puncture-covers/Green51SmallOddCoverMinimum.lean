import Green51ThreeGraphsEight
import Green51ThreeGraphsThirtyTwo
import Green51ThreeGraphsOneTwentyEight

/-! # Exact graph-cover minima in odd dimensions three, five and seven -/

open scoped Pointwise

open Green51PunctureUnions

namespace Green51OddGraphCovers

theorem small_odd_minimum (m k : ℕ) (dim : m=3 ∨ m=5 ∨ m=7) :
    possible m k ↔ 3 ≤ k := by
  have big : 2 ≤ m := by rcases dim with h|h|h <;> omega
  refine ⟨(all_bounds m big).2.1 k,fun enough => possible_mono enough ?_⟩
  rcases dim with rfl|rfl|rfl
  · exact coveredEight
  · exact coveredThirtyTwo
  · exact coveredOneTwentyEight

theorem checked_dimensions (m k : ℕ) (big : 2 ≤ m)
    (dim : Even m ∨ m≤8) : possible m k ↔ 3 ≤ k := by
  rcases dim with ev|small
  · exact (all_bounds m big).2.2 ev k
  by_cases ev : Even m
  · exact (all_bounds m big).2.2 ev k
  apply small_odd_minimum
  have odd := Nat.not_even_iff_odd.mp ev
  obtain ⟨j,h⟩ := odd
  omega

end Green51OddGraphCovers

#print axioms Green51OddGraphCovers.small_odd_minimum
#print axioms Green51OddGraphCovers.checked_dimensions
