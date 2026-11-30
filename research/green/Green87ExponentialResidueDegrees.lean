import Mathlib

/-! At a new prime-power cycle length, omitting the long cycle introduces
one exponential monomial with an incompatible degree modulo the new prime. -/

namespace Green87ExponentialResidueDegrees

open Polynomial

theorem polynomials_differ {p a : ℕ} (hp : 0 < p) (miss : ¬p∣a)
    {Q : ℚ[X]} (nonzero : Q≠0) (R : ℚ[X]) :
    X^a*expand ℚ p Q ≠ expand ℚ p R := by
  intro eq
  have d := congrArg natDegree eq
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hp).mpr nonzero),
    natDegree_X_pow,natDegree_expand,natDegree_expand] at d
  apply miss
  have both : p∣a+Q.natDegree*p := d.symm ▸ dvd_mul_left _ R.natDegree
  exact (Nat.dvd_add_iff_left (dvd_mul_left _ Q.natDegree)).mpr both

theorem separation {x : ℝ} (trans : Transcendental ℚ x) {p a : ℕ} (hp : 0 < p) (miss : ¬p∣a)
    {Q : ℚ[X]} (nonzero : Q≠0) (R : ℚ[X]) : x^a*aeval (x^p) Q ≠ aeval (x^p) R := by
  intro eq
  apply polynomials_differ hp miss nonzero R
  apply (transcendental_iff_injective.mp trans)
  simpa only [map_mul,map_pow,aeval_X,expand_aeval] using eq

end Green87ExponentialResidueDegrees

#print axioms Green87ExponentialResidueDegrees.polynomials_differ
#print axioms Green87ExponentialResidueDegrees.separation
