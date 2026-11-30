import Green51MatchingStarCompletion

/-! # Completion checks for all six full-star masks -/

open scoped Pointwise

open Green51MatchingParityExtremum
set_option maxRecDepth 200000
set_option maxHeartbeats 3000000
namespace Green51ExactFourMatchingLoss

private theorem check5410 : passes 5410=true := by decide +kernel
private theorem check8868 : passes 8868=true := by decide +kernel
private theorem check10513 : passes 10513=true := by decide +kernel
private theorem check17492 : passes 17492=true := by decide +kernel
private theorem check18570 : passes 18570=true := by decide +kernel

theorem stars_pass (a : Mask) (ha : a∈stars) : passes a=true := by
  simp only [stars,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
  · exact first_star_passes
  · exact check5410
  · exact check8868
  · exact check10513
  · exact check17492
  · exact check18570

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.stars_pass
