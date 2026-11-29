import CunninghamJonesFactorAtOne

/-! A constant-two factor has degree bounded in terms of the Jones parameter
even when the degree of the polynomial exceeds its constant term. -/
namespace CunninghamChain
open Polynomial
open scoped Polynomial

theorem jones_factor_degree_ceiling {t j : ℕ} (ht : 3≤t) (ho : Odd t) {A : ℤ[X]} (ha : A.Monic)
    (dv : A∣jonesSumPolynomial (jonesConstant t) j) (c : A.coeff 0=2) :
    (t-2)*A.natDegree ≤ j+1 := by
  let m := jonesConstant t
  have d3 : 3∣2^t+1 := by simpa using ho.nat_add_dvd_pow_add_pow 2 1
  have mp : 3*m=2*(2^t+1) := by dsimp [m,jonesConstant];have := Nat.div_mul_cancel d3;omega
  have pw : 2^t=2^(t-1)*2 := by conv_lhs => rw [show t=t-1+1 by omega,pow_succ]
  have large : 2^(t-1) ≤ m-1 := by have := Nat.two_pow_pos (t-1);omega
  have hm : 2 ≤ m := by have := Nat.pow_le_pow_right (by decide : 0<2) ht;omega
  have ev : A.eval 1 ≠0 := by
    intro h
    obtain ⟨B,hB⟩ := dv
    have eq := congrArg (fun g : ℤ[X] => g.eval 1) hB
    simp [jonesSumPolynomial,eval_finsetSum,h] at eq
    have : 0<(jonesConstant t:ℤ) := by exact_mod_cast (by omega : 0 < m)
    omega
  have absPos := Int.natAbs_pos.mpr ev
  have atOne := jones_factor_at_one_bound hm ha dv
  rw [c] at atOne
  have h : 2^((t-1)*A.natDegree)≤2^(A.natDegree+(j+1)) := by
    rw [pow_mul,pow_add]
    exact (Nat.pow_le_pow_left large _).trans ((Nat.le_mul_of_pos_right _ absPos).trans atOne)
  have ex := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h
  have eq : t-1=t-2+1 := by omega
  rw [eq,Nat.add_mul,Nat.one_mul] at ex
  omega

#print axioms jones_factor_degree_ceiling
end CunninghamChain
