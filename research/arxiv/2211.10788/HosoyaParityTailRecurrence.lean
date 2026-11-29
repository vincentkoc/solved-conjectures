import HosoyaParityPolynomial

/-! A rational recurrence whose characteristic polynomial records the transient and the six tail frequencies. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section

def recurrenceOfMonic (p : ℚ[X]) : LinearRecurrence ℚ :=
  ⟨p.natDegree, fun i => -p.coeff i⟩

private theorem recurrence_char {p : ℚ[X]} (mon : p.Monic) :
    (recurrenceOfMonic p).charPoly=p := by
  have e := p.as_sum_range
  rw [sum_range_succ,show p.coeff p.natDegree=1 from mon] at e
  simp only [recurrenceOfMonic,LinearRecurrence.charPoly,map_neg,Finset.sum_neg_distrib,
    sub_neg_eq_add]
  rw [← Fin.sum_univ_eq_sum_range (fun i => monomial i (p.coeff i))] at e
  exact (add_comm _ _).trans e.symm

def parityTailRecurrence (d t : ℕ) : LinearRecurrence ℚ :=
  recurrenceOfMonic (X^t*parityPolynomial d)

theorem parityTail_char (d t : ℕ) : (parityTailRecurrence d t).charPoly=X^t*parityPolynomial d :=
  recurrence_char ((monic_X_pow t).mul (parity_polynomial_monic d))

theorem parityTail_split (d t : ℕ) :
    ((parityTailRecurrence d t).charPoly.map (algebraMap ℚ HosoyaRadicalClasses.Golden)).Splits := by
  rw [parityTail_char,Polynomial.map_mul,Polynomial.map_pow,map_X]
  exact (Splits.X_pow _).mul (parity_polynomial_splits d)

theorem parityTail_solution (d t : ℕ) (f : ℕ→ℚ) (h : ∀ n, t≤n → residual d f n=0) :
    (parityTailRecurrence d t).IsSolution f := by
  apply (annihilated_iff_solution _ _).mp
  funext n
  rw [parityTail_char,map_mul,map_pow,aeval_X,Module.End.mul_apply,shift_power,
    parity_polynomial_apply]
  exact h _ (by omega)

#print axioms parityTail_char
#print axioms parityTail_solution
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
