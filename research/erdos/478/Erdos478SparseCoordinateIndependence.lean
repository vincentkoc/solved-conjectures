import Erdos478SparseCoordinateOutside
import Erdos478SuccessiveSubfieldIndependence

/-! Sparse polynomial coordinates along a tower of gap endpoints are linearly independent over the base field. -/
namespace Erdos478.SparseCoordinates
open Finset
noncomputable section

theorem sparse_integer_row_ne_zero {K : Type*} [Field K] [Algebra ℚ K] {s t d : ℕ}
    (y : Fin s → K) (E : Fin s → IntermediateField ℚ K)
    (past : ∀ i j,i<j → y i∈E j) (degree : ∀ i,d<(minpoly (E i) (y i)).natDegree)
    (e : Fin t → ℕ) (inj : Function.Injective e) (pos : ∀ i,0<e i) (small : ∀ i,e i≤d)
    (c : Fin t → K) (inside : ∀ i j,c j∈E i) (nc : c≠0) :
    ∀ a : Fin s → ℤ,a ≠ 0 → ∑ i,(a i:K)*sparseValue e c (y i)≠0 := by
  let : CharZero K := Algebra.charZero_of_charZero ℚ K
  apply ProjectiveErasures.independent_over_preceding_subfields _ (fun i => (E i).toSubfield)
  · intro i j h
    exact (E j).sum_mem fun l _ => (E j).mul_mem (inside j l) (pow_mem (past i j h) _)
  · exact fun i => sparse_value_outside (E i) (degree i) e inj pos small c (inside i) nc

#print axioms sparse_integer_row_ne_zero
end
end Erdos478.SparseCoordinates
