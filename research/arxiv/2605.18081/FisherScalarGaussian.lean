import Mathlib

/-! Normalization, second moment and convolution of a one-dimensional Gaussian.
The convention is variance `v`. -/

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace Arxiv.«2605.18081».GaussianPadding

noncomputable def phi (v x : ℝ) : ℝ :=
  (√(2*π*v))⁻¹ * exp (-x^2/(2*v))

private theorem eq_pdf {v : ℝ} (hv : 0 < v) : phi v = gaussianPDFReal 0 ⟨v,hv.le⟩ := by
  ext x; simp [phi, gaussianPDFReal]; rfl

theorem mass_phi {v : ℝ} (hv : 0 < v) : ∫ x, phi v x = 1 := by
  rw [eq_pdf hv]
  exact integral_gaussianPDFReal_eq_one 0 (fun h => hv.ne' (congrArg (fun w : ℝ≥0 => (w:ℝ)) h))

theorem integrable_phi {v : ℝ} (hv : 0 < v) : Integrable (phi v) :=
  eq_pdf hv ▸ integrable_gaussianPDFReal ..

theorem phi_pos {v : ℝ} (hv : 0 < v) (x : ℝ) : 0 < phi v x := by unfold phi; positivity

theorem second_phi {v : ℝ} (hv : 0 < v) : ∫ x, phi v x*x^2 = v := by
  let V : ℝ≥0 := ⟨v,hv.le⟩
  have hn : V ≠ 0 := fun h => hv.ne' (congrArg (fun w : ℝ≥0 => (w:ℝ)) h)
  have h := variance_fun_id_gaussianReal (μ := 0) (v := V)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simp only [integral_id_gaussianReal, sub_zero] at h
  rw [integral_gaussianReal_eq_integral_smul hn] at h
  rw [eq_pdf hv]
  exact h

theorem integrable_second_phi {v : ℝ} (hv : 0 < v) :
    Integrable (fun x => phi v x*x^2) := by
  by_contra h
  exact hv.ne' ((second_phi hv).symm.trans (integral_undef h))

theorem phi_convolution {v t : ℝ} (hv : 0 < v) (ht : 0 < t) (x : ℝ) :
    ∫ y, phi v y * phi t (x-y) = phi (v+t) x := by
  let w := v*t/(v+t)
  let a := v*x/(v+t)
  have hw : 0 < w := by dsimp [w]; positivity
  have hvt : 0 < v+t := add_pos hv ht
  have roots : √(2*π*v)*√(2*π*t) = √(2*π*(v+t))*√(2*π*w) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; dsimp [w]; field_simp
  have exponents (y : ℝ) : -y^2/(2*v) + -(x-y)^2/(2*t) =
      -x^2/(2*(v+t)) + -(y-a)^2/(2*w) := by
    dsimp [w,a]
    field_simp
    ring
  have integrand (y : ℝ) : phi v y * phi t (x-y) = phi (v+t) x * phi w (y-a) := by
    unfold phi
    rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2*π*(v+t)))⁻¹, ← Real.exp_add,
      ← Real.exp_add, exponents, ← mul_inv, ← mul_inv, roots]
  simp_rw [integrand]
  rw [integral_const_mul, integral_sub_right_eq_self, mass_phi hw, mul_one]

#print axioms Arxiv.«2605.18081».GaussianPadding.second_phi
#print axioms Arxiv.«2605.18081».GaussianPadding.phi_convolution

end Arxiv.«2605.18081».GaussianPadding
