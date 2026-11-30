import Erdos478FactorialMomentDeterminant
import Erdos478IntegralPolynomialCertificate

/-! The symbolic moment determinant represents the same obstruction over integers, number fields, and prime fields. -/
namespace Erdos478.SparseCoordinates
open Finset
noncomputable section

def witnessPolynomial {t s : ℕ} (e : Fin t → ℕ) (a : Fin t → Fin s → ℤ) : MvPolynomial (Fin (t*s)) ℤ :=
  (momentMatrix e a (endpointRows MvPolynomial.X)).det

theorem eval_witnessPolynomial {R : Type*} [CommRing R] {t s : ℕ} (e : Fin t → ℕ)
    (a : Fin t → Fin s → ℤ) (z : Fin (t*s) → R) :
    integerEval (witnessPolynomial e a) z=(momentMatrix e a (endpointRows z)).det := by
  unfold integerEval witnessPolynomial
  rw [map_moment_det]
  simp [endpointRows]
  rfl

theorem witness_vanishes_of_grid {F : Type*} [Field F] {t s : ℕ} (e : Fin t → ℕ)
    (a : Fin t → Fin s → ℤ) (z : Fin (t*s) → F) (c : Fin t → F) (nc : c≠0)
    (rel : ∀ i,∑ l,(a i l:F)*sparseValue e c (endpointRows z i l)=0) :
    integerEval (witnessPolynomial e a) z=0 := by
  rw [eval_witnessPolynomial]
  exact det_zero_of_relations e c nc a (endpointRows z) rel

#print axioms eval_witnessPolynomial
#print axioms witness_vanishes_of_grid
end
end Erdos478.SparseCoordinates
