import Erdos722LabelledSubgroupMass
import Erdos722SteinerSubgroupParityLaw
import Erdos722SteinerIntersectionSymmetry

/-! # Parity limits for labelled full point subgroups of Steiner quadruple fillings -/

namespace Erdos722.SlopeLimit
open Filter Topology SlopeCensus FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions
  EditSpectrum IndexTwoMotions RigidityDistance SlopeEdits DiagonalPeriods ThreeColourRows
noncomputable section
attribute [local instance] cubeOrder cubeDec

def fraction {d : ℕ} (hd : 3≤d) (g : Gauge d) (off : BlockOffsets (cubeRule d)) (z : Parts) : ℝ :=
  (Nat.card {H : Attainable hd g off // offsets d (groupKey hd g off H)=z}:ℝ)/Nat.card (Attainable hd g off)

theorem fraction_eq {d : ℕ} (hd : 3≤d) (g : Gauge d) (off : BlockOffsets (cubeRule d)) (z : Parts) :
    fraction hd g off z=subgroupLaw d z := by
  rw [subgroupLaw,←group_fibre_weight hd g off,totalWeight,(group_weight_sum hd g off).tsum_eq]
  exact (div_div_div_cancel_right₀ (powTwo_pos (3*(d:ℝ)^2/4)).ne' _ _).symm

abbrev dimension (e n : ℕ) := 2*(n+2)+e

theorem dimension_ge (e n : ℕ) : 3≤dimension e n := by unfold dimension;omega

variable (e : ℕ) (g : ∀ n, Gauge (dimension e n)) (off : ∀ n, BlockOffsets (cubeRule (dimension e n)))

/-- The growth constant applies for any choice of maximal fillings in these dimensions. -/
theorem labelled_count_limit :
    Tendsto (fun n : ℕ => (Nat.card (Attainable (dimension_ge e n) (g n) (off n)):ℝ)/scale (dimension e n))
      atTop (𝓝 (parityConstant e)) := by
  have shift : Tendsto (fun n : ℕ => n+2) atTop atTop := tendsto_atTop.2
    (fun b => (eventually_ge_atTop b).mono (fun n hn => by omega))
  apply ((totalWeight_limit e).comp shift).congr'
  exact .of_forall (fun n => (group_weight_sum (dimension_ge e n) (g n) (off n)).tsum_eq)

/-- Twice the total variation distance to the explicit parity law tends to zero. -/
theorem labelled_profile_limit :
    Tendsto (fun n : ℕ => ∑' z, |fraction (dimension_ge e n) (g n) (off n) z-parityLaw e z|)
      atTop (𝓝 0) := by
  simp only [fraction_eq]
  have shift : Tendsto (fun n : ℕ => n+2) atTop atTop := tendsto_atTop.2
    (fun b => (eventually_ge_atTop b).mono (fun n hn => by omega))
  exact (subgroupLaw_limit e).comp shift

#print axioms labelled_count_limit
#print axioms labelled_profile_limit
end
end Erdos722.SlopeLimit