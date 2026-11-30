import Green51MatchingCompletionCatalogue

/-! # Completion of the first star in the four-coordinate catalogue -/

open scoped Pointwise

set_option maxRecDepth 200000
set_option maxHeartbeats 3000000
namespace Green51ExactFourMatchingLoss

theorem first_star_passes : passes 4681=true := by decide +kernel

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.first_star_passes
