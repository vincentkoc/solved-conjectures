import Mathlib.RingTheory.Polynomial.Wronskian
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic

/-! Leading coefficients of a plane Jacobian pair satisfy a proportionality relation. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

theorem wronskian_scalar {a b : K[X]} (hb : b ≠ 0) (hw : wronskian a b = 0) :
    ∃ c : K, a = C c * b := by
  classical
  let g := GCDMonoid.gcd a b
  let u := a/g
  let v := b/g
  have dv : g ∣ b := GCDMonoid.gcd_dvd_right _ _
  have gn : g ≠ 0 := by intro eq;rw [eq,zero_dvd_iff] at dv;exact hb dv
  have gu : g*u = a := EuclideanDomain.mul_div_cancel' gn (GCDMonoid.gcd_dvd_left _ _)
  have gv : g*v = b := EuclideanDomain.mul_div_cancel' gn dv
  have cop : IsCoprime u v := isCoprime_div_gcd_div_gcd hb
  have wz : g^2 * wronskian u v = 0 := by
    calc
      _ = wronskian (g*u) (g*v) := by simp only [wronskian,derivative_mul];ring
      _ = 0 := by rw [gu,gv,hw]
  have diff := cop.wronskian_eq_zero_iff.mp ((mul_eq_zero.mp wz).resolve_left (pow_ne_zero _ gn))
  have hu := eq_C_of_derivative_eq_zero diff.1
  have hv := eq_C_of_derivative_eq_zero diff.2
  have vn : v.coeff 0 ≠ 0 := by
    intro z
    apply hb
    rw [←gv,hv,z,map_zero,mul_zero]
  refine ⟨u.coeff 0 / v.coeff 0,?_⟩
  calc
    a = g * C (u.coeff 0) := by rw [←hu,gu]
    _ = C (u.coeff 0 / v.coeff 0) * (g * C (v.coeff 0)) := by
      rw [mul_left_comm,←map_mul,div_mul_cancel₀ _ vn]
    _ = _ := by rw [←hv,gv]

theorem leading_powers {a b : K[X]} (ha : a ≠ 0) {d j : ℕ} (hd : 0<d) (hj : 0<j)
    (rel : (j:K[X])*a.derivative*b = (d:K[X])*a*b.derivative) :
    ∃ c : K, b^d = C c * a^j := by
  apply wronskian_scalar (pow_ne_zero _ ha)
  obtain ⟨D,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨J,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [wronskian,derivative_pow,derivative_pow]
  simp only [Nat.succ_sub_one, pow_succ, map_natCast]
  linear_combination b^D * a^J * rel

#print axioms Arxiv.«math.0608009».LeadingCoordinates.wronskian_scalar
#print axioms Arxiv.«math.0608009».LeadingCoordinates.leading_powers
end Arxiv.«math.0608009».LeadingCoordinates
