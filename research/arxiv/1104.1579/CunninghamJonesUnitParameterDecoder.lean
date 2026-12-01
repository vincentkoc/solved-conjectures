import CunninghamJonesFactorParameterRecovery
/-! Polynomial division reads the exponent from any possible Jones factor. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial
open scoped Polynomial
noncomputable section

def recoveredConstant (A : ℤ[X]) (j : ℕ) := (-((jonesSumPolynomial 0 j %ₘ A).coeff 0)).toNat
def exponentOf (A : ℤ[X]) (j : ℕ) := Nat.log 2 (3*recoveredConstant A j-2)-1

theorem remainder_constant {A : ℤ[X]} (ha : A.Monic) (pa : 0<A.natDegree) (j m : ℕ) :
    A∣jonesSumPolynomial m j ↔ jonesSumPolynomial 0 j %ₘ A=C (-(m:ℤ)) := by
  have id : jonesSumPolynomial m j=C (m:ℤ)+jonesSumPolynomial 0 j := by simp [jonesSumPolynomial]
  have eq : C (m:ℤ) %ₘ A=C (m:ℤ) :=
    (modByMonic_eq_self_iff ha).mpr (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp pa))
  rw [←modByMonic_eq_zero_iff_dvd ha,id,add_modByMonic,eq,map_neg]
  constructor <;> intro e <;> linear_combination e

theorem read_exponent {j t : ℕ} (odd : Odd t) {A : ℤ[X]} (ma : A.Monic)
    (pa : 0<A.natDegree) (div : A∣jonesSumPolynomial (jonesConstant t) j) :
    exponentOf A j=t := by
  have eq : recoveredConstant A j=jonesConstant t := by
    rw [recoveredConstant,(remainder_constant ma pa ..).mp div,coeff_C_zero,neg_neg,Int.toNat_natCast]
  have m:=three_constant odd
  have e : 3*jonesConstant t-2=2^(t+1):=by rw [pow_succ];omega
  rw [exponentOf,eq,e,Nat.log_pow (by decide : 1<2)]
  omega

#print axioms read_exponent
end
end CunninghamChain.JonesUnitEquations
