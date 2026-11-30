import Erdos478SparseCoordinateIndependence

/-! Cofactors use only the preceding rows. Their dot product with the last moment row is the full determinant. -/
namespace Erdos478.SparseCoordinates
open Finset Matrix
noncomputable section

theorem matrix_det_mem {K : Type*} [Field K] [Algebra ℚ K] (E : IntermediateField ℚ K)
    {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (entries : ∀ i j,A i j∈E) : A.det∈E := by
  let B : Matrix (Fin n) (Fin n) E := fun i j => ⟨A i j,entries i j⟩
  have lift : (B.det:K)=A.det := (algebraMap E K).map_det B
  exact lift ▸ B.det.property

def lastCofactor {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (j : Fin (n+1)) : R :=
  (-1)^(n+j.val)*(A.submatrix Fin.castSucc j.succAbove).det

theorem det_last_mulVec {R : Type*} [CommRing R] {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    A.det=A.mulVec (lastCofactor A) (Fin.last n) := by
  rw [Matrix.det_succ_row A (Fin.last n)]
  change _=∑ j,A (Fin.last n) j*lastCofactor A j
  simp only [lastCofactor,Fin.succAbove_last,Fin.val_last]
  apply sum_congr rfl
  intro j _
  ring

theorem lastCofactor_last_ne {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n+1)) (Fin (n+1)) K) (minor : (A.submatrix Fin.castSucc Fin.castSucc).det≠0) :
    lastCofactor A (Fin.last n)≠0 := by
  simpa only [lastCofactor,Fin.succAbove_last] using mul_ne_zero
    (pow_ne_zero (n+(Fin.last n).val) (neg_ne_zero.mpr (one_ne_zero : (1:K)≠0))) minor

#print axioms matrix_det_mem
#print axioms det_last_mulVec
#print axioms lastCofactor_last_ne
end
end Erdos478.SparseCoordinates
