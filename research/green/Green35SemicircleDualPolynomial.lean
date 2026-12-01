import Mathlib

/-! A trigonometric polynomial nonnegative on the closed right semicircle. -/

namespace Green35SemicircleDualPolynomial

noncomputable def bias : ℝ := 1 / (1 + Real.sqrt 3)

theorem positive : 0 < bias := by unfold bias; positivity

theorem scale : (6 * Real.sqrt 3 + 6) * bias = 6 := by
  unfold bias
  have h : 0 < 1 + Real.sqrt 3 := by positivity
  field_simp
  ring

theorem dual_identity (θ : ℝ) :
    6 * Real.sqrt 3 * Real.cos θ - 5 * Real.cos (2*θ) + Real.cos (4*θ) - 6 =
      8 * Real.cos θ * (Real.cos θ - Real.sqrt 3 / 2)^2 * (Real.cos θ + Real.sqrt 3) := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [show 4*θ = 2*(2*θ) by ring]
  simp only [Real.cos_two_mul]
  linear_combination (6 * Real.cos θ^2 - 2 * Real.sqrt 3 * Real.cos θ) * h

theorem dual {θ : ℝ} (hθ : 0 ≤ Real.cos θ) :
    6 ≤ 6 * Real.sqrt 3 * Real.cos θ - 5 * Real.cos (2*θ) + Real.cos (4*θ) := by
  apply sub_nonneg.mp
  rw [dual_identity]
  positivity

theorem contact {θ : ℝ} (hθ : 0 ≤ Real.cos θ) :
    6 * Real.sqrt 3 * Real.cos θ - 5 * Real.cos (2*θ) + Real.cos (4*θ) = 6 ↔
      Real.cos θ = 0 ∨ Real.cos θ = Real.sqrt 3 / 2 := by
  rw [← sub_eq_zero, dual_identity]
  have hp : 0 < Real.cos θ + Real.sqrt 3 := by positivity
  simp [mul_eq_zero, hp.ne', sub_eq_zero]

end Green35SemicircleDualPolynomial
