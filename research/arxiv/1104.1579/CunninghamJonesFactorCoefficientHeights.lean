import CunninghamJonesPaperUnitReduction
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! The coefficients of every proper monic Jones factor have bit length linear in the parameter. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Polynomial
noncomputable section

theorem jones_complex_measure (m j : ℕ) :
    ((jonesSumPolynomial m j).map (Int.castRingHom ℂ)).mahlerMeasure ≤ m+j := by
  let P:=(jonesSumPolynomial m j).map (Int.castRingHom ℂ)
  have dg : P.natDegree=j := (natDegree_map_eq_of_injective (f:=Int.castRingHom ℂ) Int.cast_injective _).trans
    (jonesSumPolynomial_shape _ _).1
  have e : P.coeff 0=m := by simp [P,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow]
  have u (i : ℕ) (hi : i<j) : P.coeff (i+1)=1 := by
    simp [P,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,Finset.mem_range,hi]
  apply P.mahlerMeasure_le_sum_norm_coeff.trans
  rw [P.sum_over_range (fun _=>norm_zero),dg,sum_range_succ',e]
  simp [Finset.sum_congr rfl (fun i (hi : i∈range j)=>congrArg norm (u i (mem_range.mp hi))),add_comm]

theorem factor_coeff_bound {j t : ℕ} {A B : ℤ[X]} (bm : B.Monic) (lt : A.natDegree<j)
    (fac : A*B=jonesSumPolynomial (jonesConstant t) j) (i : ℕ) :
    (A.coeff i).natAbs≤2^(t+2*j+2) := by
  let f:=Int.castRingHom ℂ
  have bh : 1≤(B.map f).mahlerMeasure := by
    simpa [(bm.map f).leadingCoeff] using (B.map f).leadingCoeff_le_mahlerMeasure
  have h:=norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i (A.map f) (B.map f) bh
  rw [←Polynomial.map_mul,fac,natDegree_map_eq_of_injective (f:=f) Int.cast_injective] at h
  have z:=jones_complex_measure (jonesConstant t) j
  have ch : (A.natDegree.choose i:ℝ)≤(2:ℝ)^j := by
    exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide : 0<2) lt.le)
  have small : jonesConstant t ≤ 2^(t+1) := by unfold jonesConstant;rw [pow_succ];have := Nat.two_pow_pos t;omega
  have m : jonesConstant t ≤ 2^(t+j+1) := small.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have v : j ≤ 2^(t+j+1) := j.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have b : jonesConstant t+j ≤ 2^(t+j+2) := by rw [show t+j+2=(t+j+1)+1 by omega,pow_succ];omega
  have rhs : (jonesConstant t:ℝ)+j≤(2:ℝ)^(t+j+2) := by exact_mod_cast b
  have out:=h.trans (mul_le_mul ch (z.trans rhs) (Polynomial.mahlerMeasure_nonneg _) (by positivity))
  rw [←pow_add,show j+(t+j+2)=t+2*j+2 by omega] at out
  have norm : ‖(A.map f).coeff i‖=((A.coeff i).natAbs:ℝ) := by simp [f]
  rw [norm] at out
  exact_mod_cast out

#print axioms factor_coeff_bound
end
end CunninghamChain.JonesUnitEquations
