import Erdos722SubgroupIndexEditCoordinates
import Erdos722UniformSubgroupEvents
import Erdos722SteinerProfileConstructions

/-! # The joint index and minimum-edit law in each dimension class modulo four -/

namespace Erdos722.SlopeLimit
open Filter Topology SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

def indexEdits {d : ℕ} (hd : 3≤d) (g : Gauge d) (o : BlockOffsets (cubeRule d))
    (H : Attainable hd g o) : Statistic :=
  let q := groupKey hd g o H
  (3*(d:ℤ)-2*(rankKey q:ℤ),2*costKey q-rankKey q)

def jointFraction {d : ℕ} (hd : 3≤d) (g : Gauge d) (o : BlockOffsets (cubeRule d)) (S : Set Statistic) : ℝ :=
  (Nat.card {H : Attainable hd g o // indexEdits hd g o H∈S}:ℝ)/Nat.card (Attainable hd g o)

def jointLimit (j : ℕ) (S : Set Statistic) := eventMass (parityLaw j) (statistic j ⁻¹' S)

theorem joint_fraction_eq {d : ℕ} (hd : 3≤d) (g : Gauge d) (o : BlockOffsets (cubeRule d)) (S : Set Statistic) :
    jointFraction hd g o S=eventMass (subgroupLaw d) (statistic d ⁻¹' S) := by
  have eq := selected_fibre (fun H : Attainable hd g o => offsets d (groupKey hd g o H)) (statistic d ⁻¹' S)
  rw [show (fun b => (Nat.card {a : Attainable hd g o // offsets d (groupKey hd g o a)=b}:ℝ)/
      Nat.card (Attainable hd g o))=subgroupLaw d from funext (fraction_eq hd g o)] at eq
  rw [eq,jointFraction]
  have fit (H : Attainable hd g o) : indexEdits hd g o H∈S ↔ offsets d (groupKey hd g o H)∈statistic d ⁻¹' S := by
    change _ ↔ statistic d _∈S
    rw [profile_statistic (occupied hd g o H)]
    rfl
  rw [Nat.card_congr (Equiv.subtypeEquivRight fit)]

abbrev fourthDimension (j n : ℕ) := 4*(n+1)+j

theorem fourthDimension_ge (j n : ℕ) : 3≤fourthDimension j n := by unfold fourthDimension;omega

theorem joint_index_edits (j : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (g : Gauge (fourthDimension j n)) (o : BlockOffsets (cubeRule (fourthDimension j n)))
      (S : Set Statistic), |jointFraction (fourthDimension_ge j n) g o S-jointLimit j S|<ε := by
  have grow : Tendsto (fun n : ℕ => 2*(n+1)) atTop atTop := tendsto_atTop.2
    (fun m => (eventually_ge_atTop m).mono (fun n hn => by omega))
  filter_upwards [grow.eventually (subgroup_events j hε)] with n bound
  intro g o S
  rw [joint_fraction_eq,jointLimit,show statistic (fourthDimension j n)=statistic j from
    funext (dimension_residue (n+1) j)]
  have eq : 2*(2*(n+1))+j=fourthDimension j n := by unfold fourthDimension;omega
  simpa only [eq] using bound (statistic j ⁻¹' S)

#print axioms joint_index_edits
end
end Erdos722.SlopeLimit