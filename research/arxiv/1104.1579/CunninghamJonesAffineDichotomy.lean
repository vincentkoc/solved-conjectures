import CunninghamJonesFactorAtOne

/-! A two-region estimate for the affine expression in Jones's root equation. -/
namespace CunninghamChain.JonesAuxiliary

theorem affine_norm_dichotomy (m : ℝ) (hm : 1 ≤ m) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ‖(m:ℂ) - ((m:ℂ)-1)*z‖ ≤ m*‖1-z‖ ∨
    ‖(m:ℂ) - ((m:ℂ)-1)*z‖^2 ≤ m*‖z‖^2 := by
  by_cases h : ‖(m:ℂ) - ((m:ℂ)-1)*z‖ ≤ m*‖1-z‖
  · exact Or.inl h
  right
  have sq₁ : ‖(m:ℂ)-((m:ℂ)-1)*z‖^2 =
      m^2 - 2*m*(m-1)*z.re + (m-1)^2*‖z‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have sq₂ : ‖1-z‖^2 = 1-2*z.re+‖z‖^2 := by
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have lt : (m*‖1-z‖)^2 < ‖(m:ℂ)-((m:ℂ)-1)*z‖^2 :=
    pow_lt_pow_left₀ (lt_of_not_ge h) (mul_nonneg (by linarith) (norm_nonneg _)) (by omega)
  rw [mul_pow,sq₂,sq₁] at lt
  have hr : (2*m-1)*‖z‖^2 < 2*m*z.re := by linarith only [lt]
  have hn : 1 ≤ ‖z‖^2 := one_le_pow₀ hz
  rw [sq₁]
  nlinarith only [mul_le_mul_of_nonneg_left hr.le (sub_nonneg.mpr hm),
    mul_le_mul_of_nonneg_left hn (sq_nonneg m)]

#print axioms affine_norm_dichotomy
end CunninghamChain.JonesAuxiliary
