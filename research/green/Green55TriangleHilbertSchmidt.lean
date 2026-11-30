import Mathlib

/-! # A three-matrix contraction with the counting-measure Hilbert–Schmidt norms -/

open Finset

namespace Green55TriangleHilbertSchmidt

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

noncomputable def squareMass {U W : Type*} [Fintype U] [Fintype W] (A : U → W → ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖^2

theorem dot_bound {U : Type*} [Fintype U] (a b : U → ℂ) :
    ‖∑ i, a i*b i‖ ≤ Real.sqrt (∑ i, ‖a i‖^2) * Real.sqrt (∑ i, ‖b i‖^2) := by
  calc
    _ ≤ ∑ i, ‖a i*b i‖ := norm_sum_le _ _
    _ = ∑ i, ‖a i‖ * ‖b i‖ := by simp only [norm_mul]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem triangle (A : I → K → ℂ) (B : J → K → ℂ) (C : I → J → ℂ) :
    ‖∑ i, ∑ j, C i j * ∑ k, A i k*B j k‖ ≤
      Real.sqrt (squareMass C) * (Real.sqrt (squareMass A) * Real.sqrt (squareMass B)) := by
  let u (i : I) := Real.sqrt (∑ k, ‖A i k‖^2)
  let v (j : J) := Real.sqrt (∑ k, ‖B j k‖^2)
  have huv : (∑ q : I × J, (u q.1*v q.2)^2) = squareMass A * squareMass B := by
    rw [Fintype.sum_prod_type]
    have hu (i : I) : (u i)^2 = ∑ k, ‖A i k‖^2 := Real.sq_sqrt (by positivity)
    have hv (j : J) : (v j)^2 = ∑ k, ‖B j k‖^2 := Real.sq_sqrt (by positivity)
    simp only [mul_pow,hu,hv,← Finset.mul_sum,← Finset.sum_mul,squareMass]
  have hm : 0 ≤ squareMass A := by unfold squareMass; positivity
  rw [← Fintype.sum_prod_type (f := fun q : I × J =>
    C q.1 q.2 * ∑ k, A q.1 k*B q.2 k)]
  calc
    _ ≤ ∑ q : I × J, ‖C q.1 q.2 * ∑ k, A q.1 k*B q.2 k‖ := norm_sum_le _ _
    _ ≤ ∑ q : I × J, ‖C q.1 q.2‖ * (u q.1 * v q.2) := by
      apply sum_le_sum
      intro q _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (dot_bound (A q.1) (B q.2)) (norm_nonneg _)
    _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt univ (fun q : I × J => ‖C q.1 q.2‖)
      (fun q => u q.1 * v q.2)).trans_eq (by rw [huv,Real.sqrt_mul hm,Fintype.sum_prod_type]; rfl)

end Green55TriangleHilbertSchmidt

#print axioms Green55TriangleHilbertSchmidt.dot_bound
#print axioms Green55TriangleHilbertSchmidt.triangle
