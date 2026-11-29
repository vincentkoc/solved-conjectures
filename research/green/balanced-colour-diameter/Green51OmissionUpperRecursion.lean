import Green51AverageNeighbourDeficit
import Green51ExactAvoidanceExtensions

/-! # Uniform recursion for avoiding a finite family of directions -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

theorem total_missing_charge (A T : Finset V) (j : ℕ) :
    (∑ C∈avoiding A T j,∑ z∈T,(translate z C\A).card) ≤
      T.card*((Fintype.card V-A.card)*(avoiding A T (j-1)).card) := by
  rw [sum_comm]
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (fun z (_ : z∈T) => deleted_neighbours A T j z)

theorem total_overlap_charge (A T : Finset V) (j : ℕ) :
    (∑ C∈avoiding A T j,∑ z∈T,∑ w∈T.erase z,(translate z C∩translate w C).card) ≤
      T.card*(T.card*(Fintype.card V*(avoiding A T (j-2)).card)) := by
  let b := Fintype.card V*(avoiding A T (j-2)).card
  rw [sum_comm]
  calc _ ≤ ∑ _z∈T,T.card*b := by
              apply sum_le_sum
              intro z _
              rw [sum_comm]
              calc _ ≤ ∑ _w∈T.erase z,b := sum_le_sum (fun w hw => duplicate_neighbours A T j
                      (Ne.symm (mem_erase.mp hw).1))
                   _ ≤ _ := by rw [sum_const,nsmul_eq_mul,Nat.cast_id];exact Nat.mul_le_mul_right _ (card_le_card (erase_subset ..))
       _ = _ := by simp [b]

theorem upper_extension_count (A T : Finset V) (nz : 0∉T) (j : ℕ) :
    (avoiding A T (j+1)).card*(j+1)+(avoiding A T j).card*(j+T.card*j) ≤
      (avoiding A T j).card*A.card+T.card*((Fintype.card V-A.card)*(avoiding A T (j-1)).card)+
        T.card*(T.card*(Fintype.card V*(avoiding A T (j-2)).card)) := by
  let S := avoiding A T j
  have h := sum_le_sum (fun C (good : C∈S) => avoidance_deficit good)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have eq := exact_extensions A T nz j
  have lost := total_missing_charge A T j
  have shared := total_overlap_charge A T j
  dsimp only [S] at h
  rw [←eq,Nat.mul_add]
  omega

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.total_missing_charge
#print axioms Green51BalancedOmissions.total_overlap_charge
#print axioms Green51BalancedOmissions.upper_extension_count
