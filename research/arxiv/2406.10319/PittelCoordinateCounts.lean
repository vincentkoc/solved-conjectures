import PittelFiniteMoments
import Mathlib.MeasureTheory.Constructions.Pi

/-! # Concentration for counts of admissible coordinates -/

open Finset MeasureTheory
open scoped ENNReal
namespace Arxiv.«2406.10319».RankCollisions

variable {I Ω : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω] [Finite Ω]
  [MeasurableSingletonClass Ω]

def coordinate (S : Set Ω) (i : I) : Set (I → Ω) := {x | x i ∈ S}

theorem coordinate_mass (ν : Measure Ω) [IsProbabilityMeasure ν] (S : Set Ω) (T : Finset I) :
    (Measure.pi (fun _ : I => ν)).real {x : I → Ω | ∀ i ∈ T, x i ∈ S} = (ν.real S)^T.card := by
  change (Measure.pi (fun _ : I => ν) ((T : Set I).pi (fun _ => S))).toReal = _
  rw [Measure.pi_pi_finset,prod_const,ENNReal.toReal_pow]
  rfl

theorem coordinate_single (ν : Measure Ω) [IsProbabilityMeasure ν] (S : Set Ω) (i : I) :
    (Measure.pi (fun _ : I => ν)).real (coordinate S i) = ν.real S := by
  simpa [coordinate] using coordinate_mass ν S {i}

theorem coordinate_pair (ν : Measure Ω) [IsProbabilityMeasure ν] (S : Set Ω) {i j : I}
    (h : i≠j) : (Measure.pi (fun _ : I => ν)).real (coordinate S i ∩ coordinate S j) =
      ν.real S * ν.real S := by
  have eq : {x : I → Ω | ∀ a ∈ ({i,j}:Finset I), x a ∈ S} = coordinate S i ∩ coordinate S j := by
    ext x; simp [coordinate]
  rw [← eq,coordinate_mass,card_pair h,pow_two]

theorem coordinate_deviation (ν : Measure Ω) [IsProbabilityMeasure ν] (S : Set Ω)
    {z : ℝ} (hz : 0 < z) :
    Measure.pi (fun _ : I => ν) {x | z ≤ |eventCount (I:=I) (coordinate S) x -
      Fintype.card I * ν.real S|} ≤ ENNReal.ofReal (Fintype.card I * ν.real S / z^2) := by
  have bound := event_deviation (Measure.pi (fun _ : I => ν)) (coordinate S)
    (fun i j h => by rw [coordinate_pair ν S h,coordinate_single,coordinate_single]) hz
  simpa only [coordinate_single,sum_const,card_univ,nsmul_eq_mul] using bound

end Arxiv.«2406.10319».RankCollisions

#print axioms Arxiv.«2406.10319».RankCollisions.coordinate_mass
#print axioms Arxiv.«2406.10319».RankCollisions.coordinate_single
#print axioms Arxiv.«2406.10319».RankCollisions.coordinate_pair
#print axioms Arxiv.«2406.10319».RankCollisions.coordinate_deviation
