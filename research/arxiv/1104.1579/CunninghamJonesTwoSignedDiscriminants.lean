import CunninghamJonesMixedDiscriminantModels
import CunninghamJonesActualDiscriminantDegree

/-! Exact signed discriminants of the two Jones families in one dyadic square parameter. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial Finset JonesDiscriminantRank JonesMonodromy
open scoped Classical
noncomputable section

def slotDegree (k : ℕ) := weight k+1
def disc (u k : ℕ) := actualDisc (slotDegree k) (2*u+1) (k/2)

theorem disc_quadratic (c : ℕ) : (jonesSumPolynomial c 2).discr=1-4*(c:ℤ) := by
  have shape := jonesSumPolynomial_shape c 2
  have deg : (jonesSumPolynomial c 2).degree=2 := by rw [degree_eq_natDegree (shape.2 (by decide)).ne_zero,shape.1];rfl
  rw [discr_of_degree_eq_two deg]
  norm_num [jonesSumPolynomial,sum_range_succ,coeff_X_pow,coeff_X,coeff_C]

theorem disc_cubic (c : ℕ) : (jonesSumPolynomial c 3).discr = -27*(c:ℤ)^2+14*c-3 := by
  have shape := jonesSumPolynomial_shape c 3
  have deg : (jonesSumPolynomial c 3).degree=3 := by rw [degree_eq_natDegree (shape.2 (by decide)).ne_zero,shape.1];rfl
  rw [discr_of_degree_eq_three deg]
  norm_num [jonesSumPolynomial,sum_range_succ,coeff_X_pow,coeff_X,coeff_C]
  ring

theorem dyadic_power (u a : ℕ) :
    (2:ℤ)^(2*u+1+2*a)=2*((2:ℤ)^u)^2*((2:ℤ)^a)^2 := by
  rw [pow_add,pow_add,pow_one,show 2*u=u*2 by omega,show 2*a=a*2 by omega,pow_mul,pow_mul]
  ring

theorem raw_disc (u k : ℕ) :
    -3*disc u k =
      let d := (2:ℤ)^(2*u+1+2*(k/2))
      if k%2=0 then 8*d+5 else 36*d^2+44*d+17 := by
  let a := k/2
  let t := 2*u+1+2*a
  let c := jonesConstant t
  let d := (2:ℤ)^t
  have odd : Odd t := ⟨u+a,by dsimp [t];omega⟩
  have h : 3*(c:ℤ)=2*(d+1) := by
    dsimp [c,d]
    exact_mod_cast odd_constant_identity odd
  change -3*(jonesSumPolynomial c (slotDegree k)).discr=if k%2=0 then 8*d+5 else 36*d^2+44*d+17
  by_cases even : k%2=0
  · rw [if_pos even,show slotDegree k=2 by simp [slotDegree,weight,even],disc_quadratic]
    linear_combination 4*h
  · rw [if_neg even,show slotDegree k=3 by simp [slotDegree,weight,even],disc_cubic]
    linear_combination (27*(c:ℤ)+18*(d+1)-14)*h

theorem disc_negative (u k : ℕ) : disc u k<0 := by
  have h := raw_disc u k
  dsimp only at h
  have pos : (0:ℤ)<2^(2*u+1+2*(k/2)) := by positivity
  split at h <;> nlinarith [sq_nonneg ((2:ℤ)^(2*u+1+2*(k/2)))]

#print axioms raw_disc
#print axioms disc_negative
end
end CunninghamChain.JonesMixedShiftFields
