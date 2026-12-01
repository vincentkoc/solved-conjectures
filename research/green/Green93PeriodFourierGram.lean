import Mathlib

/-! Orthogonality and the determinant of a period of monomial remainders. -/

open Finset Matrix
open scoped Matrix

namespace Green93PeriodFourierGram

variable {K : Type*} [Field K] {d m : ℕ}

def powerTable (m : ℕ) (z : Fin d → K) : Matrix (Fin d) (Fin m) K :=
  .of fun i j => z i ^ j.val

open scoped Classical in
theorem geometric_pair {z w : K} (hm : 0 < m) (hz : z^m=1) (hw : w^m=1) :
    ∑ j : Fin m, z^j.val * (w⁻¹)^j.val = if z=w then (m : K) else 0 := by
  classical
  have hw₀ : w ≠ 0 := by rintro rfl; simp [hm.ne'] at hw
  simp_rw [← mul_pow, ← div_eq_mul_inv]
  rw [Fin.sum_univ_eq_sum_range]
  by_cases he : z=w
  · simp [he, hw₀]
  · rw [if_neg he, geom_sum_eq (by simpa [div_eq_iff hw₀] using he), div_pow, hz, hw]
    simp

theorem orthogonal (hm : 0 < m) {z : Fin d → K} (hz : Function.Injective z)
    (hp : ∀ i, (z i)^m=1) :
    powerTable m z * (powerTable m fun i => (z i)⁻¹)ᵀ = (m : K) • (1 : Matrix (Fin d) _ K) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, powerTable, Matrix.of_apply, Matrix.transpose_apply]
  rw [geometric_pair hm (hp i) (hp j)]
  by_cases h : i=j <;> simp [h, hz.eq_iff]

theorem determinant (hm : 0 < m) {z : Fin d → K} (hz : Function.Injective z)
    (hp : ∀ i, (z i)^m = 1) (R : Matrix (Fin d) (Fin m) K)
    (hR : vandermonde z * R = powerTable m z)
    (hI : vandermonde (fun i => (z i)⁻¹) * R = powerTable m (fun i => (z i)⁻¹)) :
    (vandermonde z).det * (R*Rᵀ).det * (vandermonde fun i => (z i)⁻¹).det = (m:K)^d := by
  have h := orthogonal hm hz hp
  rw [← hR, ← hI, Matrix.transpose_mul] at h
  have h' : vandermonde z * (R*Rᵀ) * (vandermonde fun i => (z i)⁻¹)ᵀ =
      (m:K) • (1 : Matrix (Fin d) _ K) := by simpa [Matrix.mul_assoc] using h
  simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] using congrArg Matrix.det h'

end Green93PeriodFourierGram
