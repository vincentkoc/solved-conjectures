import PoissonPlaneLeadingPowers
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! The highest coefficient of a rank-one Jacobian controls the leading polynomials. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K]

noncomputable def dx : Derivation K K[X][X] K[X][X] :=
  PolynomialModule.equivPolynomialSelf.compDer (Polynomial.derivative' (R := K)).mapCoeffs

@[simp] theorem coeff_dx (F : K[X][X]) (i : ℕ) :
    (dx F).coeff i = (F.coeff i).derivative := rfl

noncomputable def jacobian (F G : K[X][X]) : K[X][X] :=
  dx F * G.derivative - F.derivative * dx G

theorem leading_relation (F G : K[X][X]) (h : jacobian F G = 1)
    {D J : ℕ} (hd : F.natDegree = D+1) (hj : G.natDegree = J+1) :
    ((J+1:ℕ):K[X]) * F.leadingCoeff.derivative * G.leadingCoeff =
      ((D+1:ℕ):K[X]) * F.leadingCoeff * G.leadingCoeff.derivative := by
  have dx_le (P : K[X][X]) : (dx P).natDegree ≤ P.natDegree := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [coeff_dx, coeff_eq_zero_of_natDegree_lt hi, derivative_zero]
  have l := coeff_mul_add_eq_of_natDegree_le ((dx_le F).trans hd.le)
    (show G.derivative.natDegree ≤ J by simpa [hj] using natDegree_derivative_le G)
  have r := coeff_mul_add_eq_of_natDegree_le
    (show F.derivative.natDegree ≤ D by simpa [hd] using natDegree_derivative_le F)
    ((dx_le G).trans hj.le)
  have htop := congrArg (fun p : K[X][X] => p.coeff ((D+1)+J)) h
  have heq : D+(J+1) = (D+1)+J := by omega
  rw [heq] at r
  change (dx F * G.derivative - F.derivative * dx G).coeff ((D+1)+J) = _ at htop
  rw [coeff_sub, l, r, coeff_dx, coeff_dx, coeff_derivative, coeff_derivative] at htop
  have hconst : (1 : K[X][X]).coeff ((D+1)+J) = 0 := coeff_eq_zero_of_natDegree_lt (by simp)
  rw [hconst, sub_eq_zero] at htop
  simp only [leadingCoeff, hd, hj, Nat.cast_add, Nat.cast_one]
  linear_combination htop

#print axioms Arxiv.«math.0608009».LeadingCoordinates.coeff_dx
#print axioms Arxiv.«math.0608009».LeadingCoordinates.leading_relation

end Arxiv.«math.0608009».LeadingCoordinates
