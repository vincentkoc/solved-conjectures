import Green38HeptagonEdgeHarmonics
import Mathlib.Analysis.Matrix.Order

/-! The character table and conjugation back to the seven physical vertices. -/

namespace Green38HeptagonFourierBasis

open Green38HeptagonEdgeHarmonics Matrix Finset ComplexConjugate
open scoped Matrix ComplexOrder

noncomputable def F : Matrix Vertex Vertex ℂ := Matrix.of fun x k => wave k x
noncomputable def transform (M : Matrix Vertex Vertex ℂ) := Fᴴ * M * F

theorem conj_wave (k x : Vertex) : conj (wave k x) = wave (-k) x := by
  change conj (ZMod.stdAddChar (k*x)) = ZMod.stdAddChar ((-k)*x)
  rw [neg_mul, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem zero_wave (x : Vertex) : wave 0 x = 1 := by simp [wave]

theorem sum_wave (k : Vertex) : ∑ x : Vertex, wave k x = if k=0 then 7 else 0 := by
  simpa [wave,mul_comm] using AddChar.sum_mulShift k (ZMod.isPrimitive_stdAddChar 7)

theorem orthogonal (a b : Vertex) :
    ∑ x : Vertex, conj (wave a x)*wave b x = if a=b then 7 else 0 := by
  simp_rw [conj_wave, ← add_wave, sum_wave]
  by_cases h : a=b
  · simp [h]
  · simp [h, show -a+b≠0 by intro he; apply h; linear_combination -he]

theorem column_identity : Fᴴ * F = (7:ℝ) • (1:Matrix Vertex Vertex ℂ) := by
  ext a b
  change (∑ x : Vertex, conj (wave a x)*wave b x) = _
  rw [orthogonal]
  by_cases h : a=b <;> simp [h]

theorem row_identity : F * Fᴴ = (7:ℝ) • (1:Matrix Vertex Vertex ℂ) := by
  ext a b
  change (∑ k : Vertex, wave k a * conj (wave k b)) = _
  have he (k x : Vertex) : wave k x = wave x k := by simp [wave,mul_comm]
  simp_rw [he _ a,he _ b,mul_comm (wave a _),orthogonal]
  by_cases h : b=a <;> simp [h,Ne.symm]

theorem recover (M : Matrix Vertex Vertex ℂ) :
    F * transform M * Fᴴ = (49:ℝ) • M := by
  unfold transform
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, row_identity,
    Matrix.mul_assoc _ F Fᴴ, row_identity]
  norm_num [smul_smul]

theorem psd_of_transform {M : Matrix Vertex Vertex ℂ} (h : (transform M).PosSemidef) :
    M.PosSemidef := by
  have hr := h.mul_mul_conjTranspose_same F
  rw [recover] at hr
  have hh := hr.smul (by norm_num : (0:ℝ)≤1/49)
  simpa [smul_smul] using hh

theorem entry (M : Matrix Vertex Vertex ℂ) (a b : Vertex) :
    transform M a b = ∑ x : Vertex, conj (wave a x)*(M *ᵥ wave b) x := by
  rw [transform,Matrix.mul_assoc,Matrix.mul_apply]
  rfl

end Green38HeptagonFourierBasis
