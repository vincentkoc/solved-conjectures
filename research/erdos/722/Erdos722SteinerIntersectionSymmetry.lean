import Erdos722LabelledSubgroupCensus
import Erdos722SubgroupProfileWeights

/-! # Exchange of the common intersection and span codimension for labelled Steiner subgroups -/

namespace Erdos722.SlopeLimit
open SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- The same maximal labelled Steiner filling supplies both strata. -/
theorem group_intersection_span_swap (k t u v w h d : ℕ) (hd : 3≤d)
    (eq : ambient k t u v w h=d) (g : Gauge d) (off : BlockOffsets (cubeRule d)) :
    Nat.card {H : Attainable hd g off // groupKey hd g off H=(k,u+h,v+h,w+h,h)} =
      Nat.card {H : Attainable hd g off // groupKey hd g off H=(t,u+h,v+h,w+h,h)} := by
  rw [group_stratum,group_stratum]
  have sym := count_swap k t u v w h
  unfold count at sym
  have eq' : ambient t k u v w h=d := by simpa [ambient,add_comm t k] using eq
  rwa [eq,eq'] at sym

#print axioms group_intersection_span_swap
end
end Erdos722.SlopeLimit