import Green51ConditionalSliceProbability
import Green51PermutationEventFractions
import Green51MultiplicitySamplingTail

/-! # Representation tails in one part of a fixed-size partition -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers Green51SparseReliability
open scoped Classical Pointwise
namespace Green51PartitionFailure

theorem cell_tail {n : ℕ} (A : Finset (Cube n)) (C : Finset A) (j : ℕ) (z : Cube n)
    (pos : 0 < C.card) (proper : C.card < A.card) :
    perm_fraction A (fun g => (representatives (relabel_cell A g C) z).card < j) ≤
      (A.card+1:ℝ)*exp ((j:ℝ)-((C.card:ℝ)/A.card)^2*(representatives A z).card/4) := by
  let R := fun B : Finset (Cube n) => (representatives B z).card < j
  let p : ℝ := C.card/A.card
  have pk : 0 < (A.card:ℝ) := by exact_mod_cast pos.trans proper
  have hp : p∈Set.Icc 0 1 := ⟨div_nonneg (by positivity) pk.le,
    (div_le_one pk).mpr (by exact_mod_cast proper.le)⟩
  have eq' : Green35SidonRounding.expect A (fun _ => (C.card:ℝ)/A.card)
        (fun B => @ite ℝ (R B) (Classical.propDecidable (R B)) 1 0)=below A p z j := by
    unfold below
    apply Green51SparseExtraction.expect_on_subsets
    intro B hB
    by_cases h : (representatives B z).card < j <;> simp [R,h]
  calc _ = slice_rate A C.card R := fraction_cell A C R
       _ ≤ (A.card+1:ℝ)*below A p z j := by rw [←eq'];exact from_independent A pos proper R
       _ ≤ _ := mul_le_mul_of_nonneg_left (rare_after_sampling A p hp z j) (by positivity)

end Green51PartitionFailure

#print axioms Green51PartitionFailure.cell_tail
