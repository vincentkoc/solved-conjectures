import Green51AvoidingSetGrowth

/-! # Relative sizes of adjacent slices conditioned on missing sums -/

open scoped Pointwise

open Finset Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]

theorem adjacent_counts (A T : Finset V) (nz : 0∉T) {k j : ℕ} (room : (T.card+1)*k < A.card)
    (positive : 1 ≤ j) (fits : j ≤ k) :
    (avoiding A T (j-1)).card*(A.card-(T.card+1)*k) ≤ (avoiding A T j).card*j := by
  have ds : A.card-(T.card+1)*k ≤ A.card-(T.card+1)*(j-1) :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (by omega)) _
  have step := avoiding_growth A T nz (j-1)
  rw [Nat.sub_add_cancel positive] at step
  exact (Nat.mul_le_mul_left _ ds).trans step

theorem pair_counts (A T : Finset V) (nz : 0∉T) {k j : ℕ} (room : (T.card+1)*k < A.card)
    (two : 2 ≤ j) (fits : j ≤ k) :
    (avoiding A T (j-2)).card*(A.card-(T.card+1)*k)^2 ≤ (avoiding A T j).card*j^2 := by
  let D := A.card-(T.card+1)*k
  have one := adjacent_counts A T nz room (by omega : 1 ≤ j-1) (by omega : j-1≤k)
  rw [Nat.sub_sub] at one
  have last := adjacent_counts A T nz room (by omega : 1≤j) fits
  calc _ = ((avoiding A T (j-2)).card*D)*D := by ring
       _ ≤ ((avoiding A T (j-1)).card*(j-1))*D := Nat.mul_le_mul_right _ one
       _ ≤ ((avoiding A T (j-1)).card*D)*j := by
           rw [Nat.mul_right_comm]
           exact Nat.mul_le_mul_left _ (Nat.sub_le j 1)
       _ ≤ _ := by simpa only [sq,Nat.mul_assoc] using Nat.mul_le_mul_right j last

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.adjacent_counts
#print axioms Green51BalancedOmissions.pair_counts
