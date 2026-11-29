import Green33PolynomialRootSieve

/-! The two signed factors and the gap polynomial, with fixed integer
denominators. The identity below accounts for both possible signs. -/
namespace Green33PolynomialRigidity
open Polynomial

noncomputable def signedFactor (A:ℕ[X]) (P:ℤ[X]) (d:ℕ) (s:ℤ):ℤ[X]:=
  C (2*(d:ℤ))*A.map (Nat.castRingHom ℤ)+C (d:ℤ)+C (2*s)*P

noncomputable def gapPolynomial (A:ℕ[X]) (j:ℕ):ℤ[X]:=(A.map (Nat.castRingHom ℤ))^2+C (2-(j:ℤ))

theorem signed_degree (A:ℕ[X]) (P:ℤ[X]) (d:ℕ) (s:ℤ) (dp:0<d) (less:P.natDegree<A.natDegree) :
    (signedFactor A P d s).natDegree=A.natDegree := by
  have nz:2*(d:ℤ)≠0:=mul_ne_zero (by decide) (by exact_mod_cast dp.ne')
  have deg:(C (2*(d:ℤ))*A.map (Nat.castRingHom ℤ)+C (d:ℤ)).natDegree=A.natDegree:=by
    rw [natDegree_add_C,natDegree_C_mul nz,natDegree_map_eq_of_injective (by exact Nat.cast_injective)]
  unfold signedFactor
  rw [natDegree_add_eq_left_of_natDegree_lt ((natDegree_C_mul_le ..).trans_lt (less.trans_eq deg.symm)),deg]

theorem gap_degree (A:ℕ[X]) (j:ℕ) (ad:0<A.natDegree) : 0<(gapPolynomial A j).natDegree:=by
  unfold gapPolynomial
  rw [natDegree_add_C,natDegree_pow,natDegree_map_eq_of_injective (by exact Nat.cast_injective)];omega

theorem signed_value (A:ℕ[X]) (P:ℤ[X]) (d:ℕ) (s:ℤ) (n:ℕ) :
    (signedFactor A P d s).eval (n:ℤ)=(d:ℤ)*(2*(A.eval n:ℕ)+1)+s*(2*P.eval (n:ℤ)) := by
  have ev:(A.map (Nat.castRingHom ℤ)).eval (n:ℤ)=(A.eval n:ℕ):=A.eval_map_apply (Nat.castRingHom ℤ) n
  simp only [signedFactor,eval_add,eval_mul,eval_C,ev];ring

theorem gap_value (A:ℕ[X]) (j n:ℕ) :
    (gapPolynomial A j).eval (n:ℤ)=((A.eval n:ℕ):ℤ)^2+2-j := by
  have ev:(A.map (Nat.castRingHom ℤ)).eval (n:ℤ)=(A.eval n:ℕ):=A.eval_map_apply (Nat.castRingHom ℤ) n
  simp only [gapPolynomial,eval_add,eval_pow,eval_C,ev];ring

theorem factor_product (d v t:ℤ) (k q j:ℕ) (res:d^2*k-v^2=t) (gap:k^2+2=2*q+j) :
    (d*(2*k+1)-2*v)*(d*(2*k+1)+2*v)=8*d^2*q+(d^2*(4*j-7)+4*t) := by
  have e:(k:ℤ)^2+2=2*q+j:=by exact_mod_cast gap
  linear_combination 4*d^2*e+4*res

#print axioms signed_degree
#print axioms factor_product
end Green33PolynomialRigidity
