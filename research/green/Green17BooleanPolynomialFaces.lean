import Mathlib

/-! # Restricting a polynomial to the two faces of a Boolean coordinate -/

namespace Green17BooleanPolynomialFaces

open Finset MvPolynomial

variable {R : Type*} [CommRing R] {n : ℕ}

noncomputable def low (p : MvPolynomial (Fin (n+1)) R) : MvPolynomial (Fin n) R :=
  (finSuccEquiv R n p).coeff 0

noncomputable def jump (p : MvPolynomial (Fin (n+1)) R) : MvPolynomial (Fin n) R :=
  ∑ i ∈ (finSuccEquiv R n p).support.erase 0, (finSuccEquiv R n p).coeff i

theorem low_degree (p : MvPolynomial (Fin (n+1)) R) : (low p).totalDegree ≤ p.totalDegree := by
  classical
  by_cases h : (finSuccEquiv R n p).coeff 0=0
  · simp [low,h]
  · simpa [low] using totalDegree_coeff_finSuccEquiv_add_le p 0 h

theorem jump_degree {p : MvPolynomial (Fin (n+1)) R} {d : ℕ} (h : p.totalDegree ≤ d+1) :
    (jump p).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i hi
  obtain ⟨hne,hs⟩ := mem_erase.mp hi
  have q := totalDegree_coeff_finSuccEquiv_add_le p i (Polynomial.mem_support_iff.mp hs)
  omega

theorem jump_zero {p : MvPolynomial (Fin (n+1)) R} (h : p.totalDegree=0) : jump p=0 := by
  apply sum_eq_zero
  intro i hi
  obtain ⟨hne,hs⟩ := mem_erase.mp hi
  have q := totalDegree_coeff_finSuccEquiv_add_le p i (Polynomial.mem_support_iff.mp hs)
  omega

theorem low_eval (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → R) :
    eval x (low p)=eval (Fin.cases 0 x) p := by
  simpa [low,Polynomial.coeff_zero_eq_eval_zero] using eval_polynomial_eval_finSuccEquiv (x:=x) p 0

theorem high_eval (p : MvPolynomial (Fin (n+1)) R) (x : Fin n → R) :
    eval x (low p+jump p)=eval (Fin.cases 1 x) p := by
  classical
  let q := finSuccEquiv R n p
  have h : q.eval 1=low p+jump p := by
    simp only [Polynomial.eval_eq_sum,Polynomial.sum,one_pow,mul_one]
    change ∑ i ∈ q.support, q.coeff i = q.coeff 0 + ∑ i ∈ q.support.erase 0, q.coeff i
    by_cases h0 : 0 ∈ q.support
    · exact (add_sum_erase _ _ h0).symm
    · simp [Polynomial.notMem_support_iff.mp h0]
  have h' := eval_polynomial_eval_finSuccEquiv (x:=x) p 1
  change eval x (q.eval 1)=_ at h'
  simpa [h] using h'

end Green17BooleanPolynomialFaces

#print axioms Green17BooleanPolynomialFaces.low
#print axioms Green17BooleanPolynomialFaces.jump
#print axioms Green17BooleanPolynomialFaces.low_degree
#print axioms Green17BooleanPolynomialFaces.jump_degree
#print axioms Green17BooleanPolynomialFaces.jump_zero
#print axioms Green17BooleanPolynomialFaces.low_eval
#print axioms Green17BooleanPolynomialFaces.high_eval
