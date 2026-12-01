import FormalConjectures.Wikipedia.WeighingMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Row and column Gram errors have the same squared Frobenius norm. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Matrix Finset

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def gramError {n : ℕ} (W : Square n) : Square n := W*W.transpose-3

def energy {n : ℕ} (W : Square n) : ℤ := ∑ i,∑ j,(gramError W i j)^2

theorem error_symm {n : ℕ} (W : Square n) (i j : Fin n) : gramError W i j=gramError W j i := by
  have ht : (gramError W).transpose=gramError W := by simp [gramError,transpose_sub,transpose_mul]
  exact congrArg (fun A : Square n => A j i) ht

theorem energy_trace {n : ℕ} (W : Square n) :
    energy W=((gramError W)*(gramError W)).trace := by
  unfold energy Matrix.trace
  apply sum_congr rfl
  intro i _
  change _ = ∑ j,gramError W i j*gramError W j i
  apply sum_congr rfl
  intro j _
  rw [← error_symm W i j,pow_two]

theorem shifted_square {n : ℕ} (A : Square n) :
    (A-3)*(A-3)=A*A-(A+A+A)-(A+A+A)+9 := by
  noncomm_ring
  norm_num

theorem energy_transpose {n : ℕ} (W : Square n) : energy W.transpose=energy W := by
  have h₁ := trace_mul_comm W.transpose W
  have h₂ : ((W.transpose*W)*(W.transpose*W)).trace=((W*W.transpose)*(W*W.transpose)).trace := by
    calc
      _ = (W.transpose*((W*W.transpose)*W)).trace := by simp only [Matrix.mul_assoc]
      _ = (((W*W.transpose)*W)*W.transpose).trace := trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc (W*W.transpose)]
  rw [energy_trace,energy_trace]
  simp only [gramError,transpose_transpose,shifted_square,trace_add,trace_sub,h₂,h₁]

theorem energy_nonneg {n : ℕ} (W : Square n) : 0 ≤ energy W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem exact_zero {n : ℕ} {W : Square n} (he : ∀ i j,W i j= -1 ∨ W i j=0 ∨ W i j=1) :
    IsWeighingMatrix 3 W ↔ energy W=0 := by
  have hg : IsWeighingMatrix 3 W ↔ gramError W=0 := by
    change (_ ∧ W*W.transpose=(3:ℤ) • 1) ↔ W*W.transpose-3=0
    rw [sub_eq_zero]
    simp [he]
  rw [hg]
  constructor
  · intro h
    simp [energy,h]
  · intro h
    ext i j
    have hr := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp h i (mem_univ i)
    have hc := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hr j (mem_univ j)
    change gramError W i j=0
    exact (sq_eq_zero_iff.mp hc)

#print axioms WeighingMatrix.ThreeStability.energy_transpose
#print axioms WeighingMatrix.ThreeStability.exact_zero

end WeighingMatrix.ThreeStability
