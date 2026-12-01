import CunninghamJonesLinearFactors
/-! A nonconstant factor in a fixed degree determines its exponential parameter. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial
open scoped Polynomial

theorem recover_constant {j m n : ℕ} {A : ℤ[X]} (hp : 0<A.natDegree)
    (h : A∣jonesSumPolynomial m j) (k : A∣jonesSumPolynomial n j) : m=n := by
  by_contra ne
  have nz : (m:ℤ)-(n:ℤ)≠0:=sub_ne_zero.mpr (by exact_mod_cast ne)
  have e : jonesSumPolynomial m j-jonesSumPolynomial n j=C ((m:ℤ)-n) := by
    simp [jonesSumPolynomial,map_sub]
  have l:=natDegree_le_of_dvd (e ▸ dvd_sub h k) (C_ne_zero.mpr nz)
  rw [natDegree_C] at l
  omega

theorem three_constant {t : ℕ} (odd : Odd t) : 3*jonesConstant t=2*(2^t+1) := by
  have h : 3∣2^t+1 := by simpa using odd.nat_add_dvd_pow_add_pow 2 1
  have := Nat.div_mul_cancel h
  unfold jonesConstant
  omega

theorem recover_parameter {j s t : ℕ} (hs : Odd s) (ht : Odd t) {A : ℤ[X]}
    (hp : 0<A.natDegree) (a : A∣jonesSumPolynomial (jonesConstant s) j)
    (b : A∣jonesSumPolynomial (jonesConstant t) j) : s=t := by
  have e:=recover_constant hp a b
  have n : 2^s=2^t := by have p:=three_constant hs;have q:=three_constant ht;omega
  exact Nat.pow_right_injective (by decide : 1<2) n

#print axioms recover_parameter
end CunninghamChain.JonesUnitEquations
