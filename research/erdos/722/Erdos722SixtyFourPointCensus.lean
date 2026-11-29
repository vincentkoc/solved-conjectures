import Erdos722LabelledSubgroupCensus

/-! # The labelled subgroup census on 32 and 64 points -/
namespace Erdos722.SlopeCensus
open Equiv Module Finset ThreeColourRows FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport
  MaximalMotions EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods
noncomputable section
attribute [local instance] cubeOrder cubeDec

def countsByCost (d m : ℕ) := selectedCount d fun q => decide (costKey q=m)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
theorem arithmetic_three : selectedCount 3 (fun _ => true)=1090 ∧
    (List.range 4).map (countsByCost 3)=[1,49,514,526] := by decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 4500000 in
theorem arithmetic_four : selectedCount 4 (fun _ => true)=56725 ∧
    (List.range 5).map (countsByCost 4)=[1,165,7433,46350,2776] := by decide +kernel

theorem sixty_four_point_census (g : Gauge 4) (u : BlockOffsets (cubeRule 4)) :
    Nat.card (Attainable (by decide : 3≤4) g u)=56725 ∧
      (List.range 5).map (fun m => Nat.card {H : Attainable (by decide : 3≤4) g u //
         IsLeast (editNumbers (by decide : 3≤4) g u H) m})=[1,165,7433,46350,2776] := by
  constructor
  · exact (total_census (by decide) g u).trans arithmetic_four.1
  · have eq (m : ℕ) : Nat.card {H : Attainable (by decide : 3≤4) g u //
          IsLeast (editNumbers (by decide : 3≤4) g u H) m}=countsByCost 4 m := distance_census (by decide) g u m
    simp_rw [eq]
    exact arithmetic_four.2

#print axioms arithmetic_three
#print axioms arithmetic_four
#print axioms sixty_four_point_census
end
end Erdos722.SlopeCensus
