import WallLucasTracePolynomials
import Mathlib.Algebra.Polynomial.Inductions

/-! Taylor expansion of the prime trace, including the extra prime in its quadratic term. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Polynomial

theorem prime_quadratic_coeff {p : ℕ} (hp : p.Prime) (ho : Odd p) (x : ℤ) :
    (p : ℤ) ∣ (taylor x (tracePoly p)).coeff 2 := by
  have der : (taylor x (tracePoly p)).derivative = (p : ℤ[X]) * taylor x (fibPoly p) := by
    simp [taylor_apply, derivative_comp, trace_derivative]
  have eq := congrArg (fun f : ℤ[X] => f.coeff 1) der
  simp only [coeff_derivative, Nat.reduceAdd, Nat.cast_one] at eq
  have h : (p : ℤ) ∣ (taylor x (tracePoly p)).coeff 2 * 2 := by
    use (taylor x (fibPoly p)).coeff 1
    rw [← C_eq_natCast (R := ℤ) p, coeff_C_mul] at eq
    simpa only [one_add_one_eq_two] using eq
  apply ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).resolve_right
  intro no
  have b : p ∣ 2 := by exact_mod_cast no
  have eq2 := ((Nat.dvd_prime Nat.prime_two).mp b).resolve_left hp.ne_one
  obtain ⟨a, ha⟩ := ho
  omega

theorem prime_expansion {p : ℕ} (hp : p.Prime) (ho : Odd p) (x h : ℤ) :
    ∃ b c : ℤ, (tracePoly p).eval (x + h) - (tracePoly p).eval x =
      p * (fibPoly p).eval x * h + p * b * h ^ 2 + c * h ^ 3 := by
  let T := taylor x (tracePoly p)
  obtain ⟨b, hb⟩ := prime_quadratic_coeff hp ho x
  have part (g : ℤ[X]) : g.eval h = h * g.divX.eval h + g.coeff 0 := by
    have e := congrArg (Polynomial.eval h) (X_mul_divX_add g)
    simpa using e.symm
  have h₂ : T.divX.divX.coeff 0 = p * b := by simpa [coeff_divX, T] using hb
  have h₁ : T.divX.coeff 0 = p * (fibPoly p).eval x := by
    simp [T, coeff_divX, taylor_coeff_one, trace_derivative]
  have h₀ : T.coeff 0 = (tracePoly p).eval x := taylor_coeff_zero ..
  have e := part T
  rw [part T.divX, part T.divX.divX, h₂, h₁, h₀] at e
  have val : T.eval h = (tracePoly p).eval (x + h) := by rw [taylor_eval, add_comm]
  rw [val] at e
  exact ⟨b, T.divX.divX.divX.eval h, by linarith only [e]⟩

#print axioms WallSunSun.TraceCounts.prime_quadratic_coeff
#print axioms WallSunSun.TraceCounts.prime_expansion

end WallSunSun.TraceCounts
