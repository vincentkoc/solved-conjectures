import Erdos478RencontresProductAverage
import Erdos478JointRencontresFrequencies

/-! Exact densities for rectangular events on factorial collision counts. -/

namespace Erdos478.DiscriminantCharacters
open Finset Equiv Filter Topology FrobeniusCounts FirstCollision GapDensity LowGapAction GapSieve SplittingDensity
open scoped Classical
noncomputable section

theorem rectangle_mean (P : Fin 14 → ℕ → Prop) :
    jointMean (fun b ↦ ∀ i, P i (b i)) =
      ∏ i, uniform (Perm (Fin (lengthAt i))) (fun π ↦ if P i (pointCount π) then 1 else 0) := by
  unfold jointMean
  calc
    _ = uniform RootPermutations (fun π ↦ ∏ i, if P i (pointCount (π i)) then (1:ℝ) else 0) := by
      congr 1
      funext π
      convert! all_indicator (fun i : Fin 14 ↦ P i (pointCount (π i))) using 1
      congr!
    _ = _ := uniform_pi (fun i ↦ Perm (Fin (lengthAt i)))
      (fun i π ↦ if P i (pointCount π) then 1 else 0)

/-- Simultaneous counts of prescribed sizes have the product of the exact
rencontres probabilities in the fourteen degrees. -/
theorem joint_atoms (pit : DegreeOnePrimeIdealTheorem) (b : Fin 14 → ℕ)
    (hb : ∀ i, b i ≤ lengthAt i) :
    Tendsto (fun X ↦ fraction X (fun p ↦ ∀ i, (endpoints (lengthAt i) p).card = b i)) atTop
      (𝓝 (∏ i, (((lengthAt i).choose (b i)*numDerangements (lengthAt i-b i):ℕ):ℝ)/
        (lengthAt i).factorial)) := by
  have val : jointMean (fun u ↦ ∀ i, u i=b i) = _ :=
    (rectangle_mean (fun i z ↦ z=b i)).trans (show _ = (∏ i,
      (((lengthAt i).choose (b i)*numDerangements (lengthAt i-b i):ℕ):ℝ)/(lengthAt i).factorial) by
      apply prod_congr rfl
      intro i _
      convert! permutation_atom (lengthAt i) (b i) (hb i) using 2
      congr!)
  rw [←val]
  exact joint_law pit (fun u ↦ ∀ i, u i=b i)

theorem permutation_hit (k : ℕ) :
    uniform (Perm (Fin k)) (fun g ↦ if 0<pointCount g then (1:ℝ) else 0) =
      1-(numDerangements k:ℝ)/k.factorial := by
  have atom := permutation_atom k 0 (Nat.zero_le k)
  have h : (fun g : Perm (Fin k) ↦ if 0<pointCount g then (1:ℝ) else 0) =
      (fun _ ↦ 1) - (fun g ↦ if pointCount g=0 then (1:ℝ) else 0) := by
    funext g
    by_cases hz : pointCount g=0 <;> simp [hz,Nat.pos_of_ne_zero]
  rw [h,map_sub,uniform_one,atom]
  simp

theorem simultaneous_hits (pit : DegreeOnePrimeIdealTheorem) :
    Tendsto (fun X ↦ fraction X (fun p ↦ ∀ i, 0<(endpoints (lengthAt i) p).card)) atTop
      (𝓝 (∏ i, (1-(numDerangements (lengthAt i):ℝ)/(lengthAt i).factorial))) := by
  have val : jointMean (fun u ↦ ∀ i, 0<u i) = _ :=
    (rectangle_mean (fun _ z ↦ 0<z)).trans (show _ = (∏ i,
      (1-(numDerangements (lengthAt i):ℝ)/(lengthAt i).factorial)) by
      apply prod_congr rfl
      intro i _
      convert! permutation_hit (lengthAt i) using 2
      congr!)
  rw [←val]
  exact joint_law pit (fun u ↦ ∀ i, 0<u i)

#print axioms rectangle_mean
#print axioms joint_atoms
#print axioms permutation_hit
#print axioms simultaneous_hits
end
end Erdos478.DiscriminantCharacters
