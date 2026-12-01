import RationalDistanceEdgeQuartic
import Mathlib.NumberTheory.Real.Irrational

/-! The discriminant of the quartic imposed by the third corner. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

/-- Coefficients of the fixed-gap quartic in descending order. -/
def coeff₄ (k l : ℤ) := l^2+(k+l)^2
def coeff₃ (k l : ℤ) := -4*k*l*(k+l)
def coeff₂ (k l : ℤ) := 2*k^2*l^2-2*k*l*(k+l)^2
def coeff₁ (k l : ℤ) := 4*k^2*l^2*(k+l)
def coeff₀ (k l : ℤ) := l^2*k^4+(k*l*(k+l))^2

theorem quartic_expansion (k l y : ℤ) :
    quartic k l y = coeff₄ k l*y^4+coeff₃ k l*y^3+coeff₂ k l*y^2+coeff₁ k l*y+coeff₀ k l := by
  unfold quartic horizontal vertical coeff₄ coeff₃ coeff₂ coeff₁ coeff₀
  ring

/-- The usual discriminant of a quartic, in its five coefficients. -/
def disc₄ {R : Type*} [CommRing R] (a b c d e : R) : R :=
  256*a^3*e^3 - 192*a^2*b*d*e^2 - 128*a^2*c^2*e^2 +
  144*a^2*c*d^2*e - 27*a^2*d^4 + 144*a*b^2*c*e^2 -
  6*a*b^2*d^2*e - 80*a*b*c^2*d*e + 18*a*b*c*d^3 +
  16*a*c^4*e - 4*a*c^3*d^2 - 27*b^4*e^2 +
  18*b^3*c*d*e - 4*b^3*d^3 - 4*b^2*c^3*e + b^2*c^2*d^2

theorem double_root_disc {R : Type*} [CommRing R] {a b c d e z : R}
    (h : a*z^4+b*z^3+c*z^2+d*z+e=0) (h' : 4*a*z^3+3*b*z^2+2*c*z+d=0) :
    disc₄ a b c d e=0 := by
  have hd : d= -(4*a*z^3+3*b*z^2+2*c*z) := by linear_combination h'
  have he : e=3*a*z^4+2*b*z^3+c*z^2 := by linear_combination h-z*h'
  rw [hd,he]
  unfold disc₄
  ring

set_option maxHeartbeats 1000000 in
theorem discriminant_identity (k l : ℤ) :
    disc₄ (coeff₄ k l) (coeff₃ k l) (coeff₂ k l) (coeff₁ k l) (coeff₀ k l) =
      512*k^6*l^6*(k+l)^4*((k-l)^2-2*l^2)^2*((k+l)^2-2*l^2)^2 := by
  unfold disc₄ coeff₄ coeff₃ coeff₂ coeff₁ coeff₀
  ring

private theorem pell_nonzero (u : ℤ) {l : ℤ} (hl : 0<l) : u^2-2*l^2 ≠ 0 := by
  intro h
  have hr : (u:ℝ)^2=2*(l:ℝ)^2 := by exact_mod_cast (show u^2=2*l^2 by omega)
  have hlr : (0:ℝ)<l := by exact_mod_cast hl
  have he : (|u|:ℤ)/ (l:ℝ) = Real.sqrt 2 := by
    rw [div_eq_iff (ne_of_gt hlr)]
    push_cast
    have ht := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hsq : |(u:ℝ)|^2 = (Real.sqrt 2*l)^2 := by rw [sq_abs, mul_pow, ht, hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exact hpos
    · have hnon := abs_nonneg (u:ℝ)
      have hp : 0 < Real.sqrt 2*(l:ℝ) := by positivity
      linarith
  exact irrational_sqrt_two.ne_rational |u| l he.symm

theorem discriminant_ne_zero {k l : ℤ} (hk : 0<k) (hl : 0<l) :
    disc₄ (coeff₄ k l) (coeff₃ k l) (coeff₂ k l) (coeff₁ k l) (coeff₀ k l) ≠ 0 := by
  rw [discriminant_identity]
  have hs : k+l≠0 := by omega
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ hk.ne')) (pow_ne_zero _ hl.ne')) (pow_ne_zero _ hs))
    (pow_ne_zero _ (pell_nonzero (k-l) hl))) (pow_ne_zero _ (pell_nonzero (k+l) hl))

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.discriminant_identity
#print axioms RationalDistanceProblem.Edge.discriminant_ne_zero
