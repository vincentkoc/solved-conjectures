import Green51MatchingCompletionCatalogue

/-! # Completion checks for the fifteen score-three masks -/

open scoped Pointwise

open Green51MatchingParityExtremum
set_option maxRecDepth 200000
set_option maxHeartbeats 3000000
namespace Green51ExactFourMatchingLoss

private theorem check4794 : passes 4794=true := by decide +kernel
private theorem check5585 : passes 5585=true := by decide +kernel
private theorem check6415 : passes 6415=true := by decide +kernel
private theorem check7780 : passes 7780=true := by decide +kernel
private theorem check8791 : passes 8791=true := by decide +kernel
private theorem check9532 : passes 9532=true := by decide +kernel
private theorem check10722 : passes 10722=true := by decide +kernel
private theorem check11913 : passes 11913=true := by decide +kernel
private theorem check17356 : passes 17356=true := by decide +kernel
private theorem check17575 : passes 17575=true := by decide +kernel
private theorem check18553 : passes 18553=true := by decide +kernel
private theorem check20242 : passes 20242=true := by decide +kernel
private theorem check29473 : passes 29473=true := by decide +kernel
private theorem check29770 : passes 29770=true := by decide +kernel
private theorem check30868 : passes 30868=true := by decide +kernel

theorem pairs_pass (a : Mask) (ha : a∈pairs) : passes a=true := by
  simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact check4794
  · exact check5585
  · exact check6415
  · exact check7780
  · exact check8791
  · exact check9532
  · exact check10722
  · exact check11913
  · exact check17356
  · exact check17575
  · exact check18553
  · exact check20242
  · exact check29473
  · exact check29770
  · exact check30868

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.pairs_pass
