import CunninghamJonesRungePolynomials

/-! Cancellation above the middle degree in the squared polynomial approximation. -/
open Polynomial Finset
namespace CunninghamChain.JonesRunge

noncomputable def numerator (q : ℕ) : ℤ[X] := (X-1)*truncation q^2
noncomputable def residual (q : ℕ) : ℤ[X] :=
  truncation q^2-C (scale q^2)*(X*∑ i ∈ range (2*q), X^i)

theorem numerator_derivative (q : ℕ) :
    X*derivative (numerator q)-C (2*(q:ℤ)+1)*numerator q =
      C ((2*(q:ℤ)+1)*oddProduct q)*truncation q := by
  unfold numerator
  simp only [derivative_mul,derivative_sub,derivative_X,derivative_one,sub_zero,
    derivative_pow,one_mul,Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have h:=differential q
  simp only [map_add,map_mul,map_one,map_ofNat] at *
  linear_combination truncation q * h

theorem numerator_top (q : ℕ) :
    (numerator q).natDegree=2*q+1 ∧ (numerator q).leadingCoeff=scale q^2 := by
  have a := truncation_top q
  have hn : truncation q ≠ 0 := by
    intro e; rw [e,leadingCoeff_zero] at a
    exact (ne_of_gt (scale_pos q)) a.2.symm
  have xne : (X-1 : ℤ[X])≠0 := X_sub_C_ne_zero 1
  unfold numerator
  rw [natDegree_mul xne (pow_ne_zero 2 hn),natDegree_pow,
      leadingCoeff_mul, leadingCoeff_pow,
      show (X-1:ℤ[X]).leadingCoeff=1 from leadingCoeff_X_sub_C 1,
      show (X-1:ℤ[X]).natDegree=1 from natDegree_X_sub_C 1,
      one_mul,a.1,a.2]
  omega

theorem numerator_gap {q k : ℕ} (hk : q < k) (hne : k ≠ 2*q+1) :
    (numerator q).coeff k=0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have h:=congrArg (fun p : ℤ[X] => p.coeff (i+1)) (numerator_derivative q)
  have ha : (truncation q).coeff (i+1)=0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [(truncation_top q).1]; exact hk)
  simp only [coeff_sub,coeff_X_mul,coeff_derivative,coeff_C_mul,ha,mul_zero] at h
  have nn : (i:ℤ)+1-(2*(q:ℤ)+1)≠0 := by omega
  apply (mul_eq_zero.mp (show ((i:ℤ)+1-(2*(q:ℤ)+1))*(numerator q).coeff (i+1)=0 by
    linear_combination h)).resolve_left nn

theorem corrected_degree (q : ℕ) :
    (numerator q - C (scale q^2)*X^(2*q+1)).natDegree ≤ q := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  by_cases same : k=2*q+1
  · subst k
    have top:=numerator_top q
    rw [coeff_sub,coeff_C_mul,coeff_X_pow_self,mul_one,←top.1,coeff_natDegree,top.2,sub_self]
  · rw [coeff_sub,coeff_C_mul,coeff_X_pow,if_neg same,mul_zero,numerator_gap hk same,sub_zero]

theorem residual_identity (q : ℕ) :
    (X-1)*residual q = (numerator q-C (scale q^2)*X^(2*q+1))+C (scale q^2)*X := by
  have h:=geom_sum_mul (X:ℤ[X]) (2*q)
  unfold numerator residual
  rw [pow_succ]
  linear_combination -C (scale q^2)*X*h

theorem residual_degree {q : ℕ} (hq : 0 < q) : (residual q).natDegree < q := by
  by_cases hz : residual q=0
  · simpa [hz] using hq
  have degree := natDegree_add_le_of_degree_le (corrected_degree q)
    (show (C (scale q^2)*X).natDegree ≤ q by
      calc _ ≤ (C (scale q^2)).natDegree+(X:ℤ[X]).natDegree := natDegree_mul_le
           _ ≤ q := by simp;omega)
  rw [←residual_identity, natDegree_mul (show (X-1:ℤ[X])≠0 from X_sub_C_ne_zero 1) hz,
    show (X-1:ℤ[X]).natDegree=1 from natDegree_X_sub_C 1] at degree
  omega

#print axioms residual_degree
end CunninghamChain.JonesRunge
