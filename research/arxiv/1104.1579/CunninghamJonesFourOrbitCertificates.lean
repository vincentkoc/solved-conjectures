import CunninghamJonesWeightedReflectionSearch

/-! Exhaustion of the four possible weight patterns modulo four. -/
namespace CunninghamChain.CyclicJones.Weighted
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem zero_closed : closed 0 27 (initial 0)=true := by decide +kernel
private theorem one_closed : closed 1 27 (initial 1)=true := by decide +kernel
private theorem two_closed : closed 2 27 (initial 2)=true := by decide +kernel
private theorem three_closed : closed 3 27 (initial 3)=true := by decide +kernel

theorem four_closed (c : ℤ) (lo : 0≤c) (hi : c<4) : closed c 27 (initial c)=true := by
  interval_cases c
  · exact zero_closed
  · exact one_closed
  · exact two_closed
  · exact three_closed

#print axioms four_closed
end CunninghamChain.CyclicJones.Weighted
