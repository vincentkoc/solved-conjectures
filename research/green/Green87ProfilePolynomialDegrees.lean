import Green87CappedCyclePolynomials

/-! Degree bounds of capped probability cells and the exact monomial for
an entirely unsaturated profile. -/

namespace Green87ProfilePolynomialDegrees

open Finset Polynomial Green87CappedCyclePolynomials

theorem exact_deg (L j m : ℕ) : (exactPoly L j m).natDegree ≤ L/j := by
  calc
    _ ≤ (X^(L/j):ℚ[X]).natDegree+(C (coefficient j m)).natDegree := natDegree_mul_le
    _ = _ := by simp

theorem cell_deg (L j cap m : ℕ) : (cellPoly L j cap m).natDegree ≤ L/j := by
  by_cases h : m=cap
  · rw [cellPoly,if_pos h]
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ (fun r _ => exact_deg _ _ r)))
  · simpa [cellPoly,h] using exact_deg L j m

noncomputable def rowPoly (L k : ℕ) (I J : Finset ℕ) (b : ℕ → ℕ) : ℚ[X] :=
  (∏ i∈I,cellPoly L i k (b i))*X^(∑ i∈J,L/i)

theorem row_deg (L k : ℕ) (I J : Finset ℕ) (b : ℕ → ℕ) :
    (rowPoly L k I J b).natDegree ≤ (∑ i∈I,L/i)+(∑ i∈J,L/i) := by
  apply natDegree_mul_le.trans
  apply add_le_add
  · exact (natDegree_prod_le _ _).trans (sum_le_sum (fun i _ => cell_deg _ _ _ _))
  · simp

theorem monomial_row (L k : ℕ) (I J : Finset ℕ) (b : ℕ → ℕ) (no : ∀ i∈I, b i≠k) :
    rowPoly L k I J b=C (∏ i∈I,coefficient i (b i))*X^((∑ i∈I,L/i)+(∑ i∈J,L/i)) := by
  unfold rowPoly
  have eq (i) (hi : i∈I) : cellPoly L i k (b i)=C (coefficient i (b i))*X^(L/i) := by
    rw [cellPoly,if_neg (no i hi),exactPoly,mul_comm]
  rw [prod_congr rfl eq,prod_mul_distrib,←map_prod,Finset.prod_pow_eq_pow_sum, pow_add]
  ring

theorem coefficient_pos {j : ℕ} (hj : 0 < j) (m : ℕ) : 0 < coefficient j m := by
  unfold coefficient
  positivity

end Green87ProfilePolynomialDegrees

#print axioms Green87ProfilePolynomialDegrees.exact_deg
#print axioms Green87ProfilePolynomialDegrees.cell_deg
#print axioms Green87ProfilePolynomialDegrees.rowPoly
#print axioms Green87ProfilePolynomialDegrees.row_deg
#print axioms Green87ProfilePolynomialDegrees.monomial_row
#print axioms Green87ProfilePolynomialDegrees.coefficient_pos
