import Green51OddCircuitSlices
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Average support of symmetric differences over subfamilies -/

open Finset
open scoped Classical symmDiff
namespace Green51CircuitMatching
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- Circuit coordinates with odd incidence in the selected rows. -/
def bits (S : ι → Finset α) (T : Finset ι) := T.fold (fun U V : Finset α => U ∆ V) ∅ S

theorem bits_subset (S : ι → Finset α) (T : Finset ι) : bits S T ⊆ T.biUnion S := by
  classical
  induction T using Finset.induction with
  | empty => simp [bits]
  | insert x T hx ih =>
    rw [bits, fold_insert hx, biUnion_insert]
    exact symmDiff_subset_union.trans (union_subset_union_right ih)

/-- Half of all subfamilies of rows have odd incidence at any coordinate that occurs. -/
theorem half_coordinate (S : ι → Finset α) {T : Finset ι} {a : α} (seen : a ∈ T.biUnion S) :
    2 * (∑ U ∈ T.powerset, if a ∈ bits S U then 1 else 0) = 2^T.card := by
  classical
  obtain ⟨i, hi, ha⟩ := mem_biUnion.mp seen
  let R := T.erase i
  have ni : i ∉ R := notMem_erase _ _
  have eq : insert i R = T := insert_erase hi
  let f (U : Finset ι) : ℕ := if a ∈ bits S U then 1 else 0
  have both (U : Finset ι) (hU : U ∈ R.powerset) : f U + f (insert i U) = 1 := by
    have outside : i ∉ U := fun h => ni (mem_powerset.mp hU h)
    have flip : bits S (insert i U) = S i ∆ bits S U := fold_insert outside
    by_cases hit : a ∈ bits S U <;> simp [f, flip, mem_symmDiff, ha, hit]
  change 2 * (∑ U ∈ T.powerset, f U) = _
  rw [← eq, sum_powerset_insert ni f, ← sum_add_distrib, sum_congr rfl both,
    card_insert_of_notMem ni, pow_succ]
  simp [Nat.mul_comm]

theorem mean_support (S : ι → Finset α) (T : Finset ι) :
    2 * (∑ U ∈ T.powerset, (bits S U).card) = 2^T.card * (T.biUnion S).card := by
  classical
  let B := T.biUnion S
  have count (U : Finset ι) (hu : U ∈ T.powerset) :
      (bits S U).card = ∑ a ∈ B, if a ∈ bits S U then 1 else 0 := by
    have sub : bits S U ⊆ B := (bits_subset S U).trans (biUnion_subset_biUnion_of_subset_left S (mem_powerset.mp hu))
    simp [inter_eq_right.mpr sub]
  calc
    _ = 2 * (∑ U ∈ T.powerset, ∑ a ∈ B, if a ∈ bits S U then 1 else 0) := by rw [sum_congr rfl count]
    _ = ∑ a ∈ B, 2 * (∑ U ∈ T.powerset, if a ∈ bits S U then 1 else 0) := by rw [sum_comm, mul_sum]
    _ = ∑ _a ∈ B, 2^T.card := sum_congr rfl (fun _ ha => half_coordinate S ha)
    _ = _ := by simp [B, smul_eq_mul, Nat.mul_comm]

end Green51CircuitMatching
#print axioms Green51CircuitMatching.bits
#print axioms Green51CircuitMatching.bits_subset
#print axioms Green51CircuitMatching.half_coordinate
#print axioms Green51CircuitMatching.mean_support
