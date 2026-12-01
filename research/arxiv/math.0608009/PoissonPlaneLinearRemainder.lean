import PoissonPlaneProperPower

/-! Subtracting a polynomial in a linear-in-`y` coordinate leaves a polynomial in `x`. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

theorem linear_remainder {F G : K[X][X]} (h : jacobian F G = 1) (hf : F.natDegree = 1) :
    ∃ (H g : K[X]), G = aeval F H + C g ∧ jacobian F (C g) = 1 := by
  suffices step : ∀ n (P : K[X][X]), P.natDegree = n → jacobian F P = 1 →
      ∃ (H g : K[X]), P = aeval F H + C g ∧ jacobian F (C g) = 1 by
    exact step _ G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hp one
    by_cases z : P.natDegree = 0
    · have eq := eq_C_of_natDegree_eq_zero z
      exact ⟨0,P.coeff 0,by simpa using eq,eq ▸ one⟩
    · obtain ⟨c,k,lt,jac⟩ := reduce_once F P one (by omega) (by omega) (hf ▸ one_dvd _)
      obtain ⟨H,g,eq,base⟩ := ih _ (lt.trans_le hp.le) _ rfl jac
      refine ⟨H + C c * X^k,g,?_,base⟩
      rw [map_add,map_mul,map_pow,aeval_X,aeval_C]
      change P = aeval F H + C (C c) * F^k + C g
      linear_combination eq

theorem linear_normal_form {F G : K[X][X]} (h : jacobian F G = 1) (hf : F.natDegree = 1) :
    ∃ (a u v : K) (b H : K[X]), a*u = -1 ∧
      F = C (C a) * X + C b ∧ G = aeval F H + C (C u * X + C v) := by
  obtain ⟨H,g,eq,base⟩ := linear_remainder h hf
  have form := eq_X_add_C_of_degree_le_one (p := F) (degree_le_of_natDegree_le hf.le)
  have diff : F.derivative = C (F.coeff 1) := by
    conv_lhs => rw [form]
    simp
  rw [jacobian,derivative_C,dx_C,mul_zero,zero_sub,diff,←map_mul] at base
  have unit : F.coeff 1 * g.derivative = -1 := C_injective (R := K[X]) (by simpa using (neg_eq_iff_eq_neg.mp base))
  have un : IsUnit (F.coeff 1 * g.derivative) := unit ▸ isUnit_one.neg
  have af := isUnit_of_mul_isUnit_left un
  have ug := isUnit_of_mul_isUnit_right un
  have fa := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr
    (isUnit_iff_degree_eq_zero.mp af).le)
  have gu := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr
    (isUnit_iff_degree_eq_zero.mp ug).le)
  let u := g.derivative.coeff 0
  have zero : (g - C u * X).derivative = 0 := by
    simp only [derivative_sub,derivative_mul,derivative_C,derivative_X,zero_mul,mul_one,zero_add,add_zero]
    exact sub_eq_zero.mpr gu
  have affine := eq_C_of_derivative_eq_zero zero
  simp only [coeff_sub, coeff_mul_X_zero, sub_zero] at affine
  refine ⟨(F.coeff 1).coeff 0,u,g.coeff 0,F.coeff 0,H,?_,?_,?_⟩
  · apply C_injective (R := K)
    rw [map_mul,←fa,show C u = g.derivative from gu.symm,unit]
    simp
  · calc
      F = _ := form
      _ = _ := by rw [←fa]
  · rw [eq]
    congr 2
    linear_combination affine

#print axioms Arxiv.«math.0608009».LeadingCoordinates.linear_normal_form

#print axioms Arxiv.«math.0608009».LeadingCoordinates.linear_remainder

end Arxiv.«math.0608009».LeadingCoordinates
