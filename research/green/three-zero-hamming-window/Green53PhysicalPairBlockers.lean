import Green53HeavyColumnImages
import Green53TwoStepStarOmissions
import Green53PhysicalCosetDimensions

/-! # The quotient-column obstruction for the physical sumset above the median -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

def majority_columns {K n : ℕ} (b : Fin K → Frame n) (d : ℕ) : Prop :=
  ∀ Q : Cube n →ₗ[F] Cube d, Function.Surjective Q → ∃ i,2^d<2*(column_labels Q (b i)).card

theorem pair_blocking {K n R d : ℕ} {b : Fin K → Frame n} (good : majority_columns b d)
    (rad : n<2*R) (c : Fin K → Cube n) (T : Finset (Cube n)) : blocks d (omitted b c R T) := by
  intro Q onto w
  obtain ⟨i,hi⟩ := good Q onto
  obtain ⟨j,k,hjk⟩ := column_pair Q (b i) hi (w-Q ((b i).symm 1))
  refine ⟨_,pair_omission b rad c T i j k,?_⟩
  rw [map_add,map_add,add_assoc,hjk]; abel

theorem dimension_upper {K n R d : ℕ} {b : Fin K → Frame n} (good : majority_columns b d)
    (rad : n<2*R) (len : d≤n) (c : Fin K → Cube n) (T : Finset (Cube n)) :
    maxCosetDim F (Cube n) (erased_uncovered b c R T+erased_uncovered b c R T)≤n-(d+1) := by
  rw [←omitted_complement]
  exact blocking_dimension len (pair_blocking good rad c T)

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.majority_columns
#print axioms Green53ThreeZeroHammingWindow.pair_blocking
#print axioms Green53ThreeZeroHammingWindow.dimension_upper
