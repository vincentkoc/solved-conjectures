import CunninghamJonesParameterDiscriminant

/-! Euclidean elimination for the discriminant of the Jones quintic,
using the cubic and the linear remainders of its derivative. -/
namespace CunninghamChain.QuinticBanks
open Polynomial JonesDiscriminantRank
open scoped Polynomial
noncomputable section

def poly (c : ℚ) : ℚ[X] := X^5+X^4+X^3+X^2+X+C c
def deriv : ℚ[X] := 5*X^4+4*X^3+3*X^2+2*X+1
def remThree (c : ℚ) : ℚ[X] := 6*X^3+12*X^2+18*X+C (25*c-1)
def remOne (c : ℚ) : ℚ[X] := C (125-125*c)*X+C (150*c)
def delta {R : Type*} [Ring R] (c : R) := 3125*c^4-3344*c^3+2190*c^2-800*c+125

theorem elim_five (c : ℚ) : (25:ℚ)^4*resultant deriv (poly c) 4 5 =
    5^2*resultant deriv (remThree c) 4 3 := by
  have deg : deriv.natDegree≤4 := by unfold deriv;compute_degree!
  have rd : (remThree c).natDegree≤3 := by unfold remThree;compute_degree!
  have eq : C 25*poly c=remThree c+deriv*(5*X+1) := by
    simp only [poly,remThree,deriv,map_sub,map_mul,map_ofNat,map_one];ring
  have small : (5*X+1:ℚ[X]).natDegree≤1 := by compute_degree!
  rw [←resultant_C_mul_right,eq,resultant_add_mul_right _ _ _ _ _ (by omega) deg]
  rw [show 5=3+2 by decide,resultant_add_right_deg _ _ _ _ _ rd]
  have coeff : deriv.coeff 4=5 := by unfold deriv;simp [coeff_add,coeff_X_pow,coeff_ofNat_mul,coeff_X,coeff_one]
  rw [coeff]

theorem elim_four (c : ℚ) : resultant deriv (remThree c) 4 3=resultant (remThree c) (remOne c) 3 1 := by
  have deg : (remThree c).natDegree≤3 := by unfold remThree;compute_degree!
  have rd : (remOne c).natDegree≤1 := by unfold remOne;compute_degree!
  have eq : C 6*deriv=remOne c+remThree c*(5*X-6) := by
    simp only [remOne,remThree,deriv,map_sub,map_mul,map_ofNat,map_one];ring
  have small : (5*X-6:ℚ[X]).natDegree≤1 := by compute_degree!
  have h := resultant_C_mul_right (remThree c) deriv 3 4 (6:ℚ)
  rw [eq,resultant_add_mul_right _ _ _ _ _ (by omega) deg] at h
  rw [show 4=1+3 by decide,resultant_add_right_deg _ _ _ _ _ rd] at h
  have coeff : (remThree c).coeff 3=6 := by unfold remThree;simp [coeff_add,coeff_X_pow,coeff_ofNat_mul,coeff_X,coeff_one]
  rw [coeff] at h
  rw [resultant_comm]
  norm_num at h ⊢
  linarith only [h]

theorem discr_value {c : ℚ} (ne : c≠1) : signedResultant 5 (poly c)=delta c := by
  let a := 125-125*c
  let b := 150*c
  have nz : a≠0 := by dsimp [a];intro h;apply ne;linarith
  have deg : (remThree c).natDegree≤3 := by unfold remThree;compute_degree!
  have lin : remOne c=C a*(X+C (b/a)) := by
    have h : a*(b/a)=b := by field_simp
    rw [mul_add,←C_mul,h];rfl
  have h := elim_five c
  rw [elim_four,lin,resultant_C_mul_right,resultant_X_add_C_right _ _ _ deg] at h
  simp only [remThree,eval_add,eval_mul,eval_X,eval_pow,eval_ofNat,eval_C] at h
  have der : (poly c).derivative=deriv := by
    simp [poly,deriv,derivative_pow,map_ofNat]
  change (-1:ℚ)^(5*(5-1)/2)*resultant (poly c).derivative (poly c) (5-1) 5=_
  rw [der]
  dsimp [a,b] at h nz
  field_simp [nz] at h
  unfold delta
  norm_num
  linear_combination h / 390625

#print axioms elim_five
#print axioms elim_four
#print axioms discr_value
end
end CunninghamChain.QuinticBanks
