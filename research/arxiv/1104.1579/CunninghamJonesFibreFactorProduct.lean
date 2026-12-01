import CunninghamJonesEisensteinUnitFibre
import CunninghamJonesFactorParameterRecovery
/-! Both monic factors of a Jones specialization have a controlled product on the zero fibre. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem fibre_nonzero_root {j : ℕ} (hj : 0<j) {z : K} (h : aeval z (fibre j)=0) : z≠0 := by
  rintro rfl
  have eq : ((fibre j).coeff 0:K)=0 := by simpa [aeval_def] using h
  rw [fibre_coeff_low j 0 hj] at eq
  push_cast at eq
  exact (mul_ne_zero (by norm_num : (3:K)≠0) (pow_ne_zero _ (by norm_num : (2:K)≠0))) eq

theorem zero_identity (j : ℕ) {z : K} (nz : z≠0) :
    2*aeval z (fibre j)=z^j*(2+3*aeval (2/z) (jonesSumPolynomial 0 j)) := by
  induction j with
  | zero => simp [jonesSumPolynomial]
  | succ j ih =>
    rw [fibre_succ,jonesSumPolynomial_succ,map_add,map_mul,aeval_X,aeval_C,
      map_add,map_pow,aeval_X,div_pow]
    push_cast
    rw [pow_succ z j]
    have p : z^(j+1)≠0:=pow_ne_zero _ nz
    field_simp [nz] at ih ⊢
    linear_combination (norm := (norm_num <;> ring)) z*ih

theorem product_at_fibre {j t : ℕ} (hj : 0<j) (odd : Odd t) {z : K}
    (root : aeval z (fibre j)=0) {A B : ℤ[X]}
    (fac : A*B=jonesSumPolynomial (jonesConstant t) j) :
    3*aeval (2/z) A*aeval (2/z) B=(2:K)^(t+1) := by
  have nz:=fibre_nonzero_root hj root
  have eq:=zero_identity j nz
  rw [root,mul_zero,eq_comm,mul_eq_zero] at eq
  have e:=eq.resolve_left (pow_ne_zero _ nz)
  have m:=three_constant odd
  have mc : (3:K)*(jonesConstant t:ℕ)=2*(2^t+1) := by exact_mod_cast m
  have ident : jonesSumPolynomial (jonesConstant t) j=C (jonesConstant t:ℤ)+jonesSumPolynomial 0 j := by
    simp [jonesSumPolynomial]
  rw [mul_assoc,←map_mul,fac,ident,map_add,aeval_C]
  push_cast
  rw [pow_succ]
  linear_combination mc+e

#print axioms product_at_fibre
end
end CunninghamChain.JonesUnitEquations
