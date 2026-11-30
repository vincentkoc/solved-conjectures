import MargulisFinitePolynomialTests

/-! Near the identity, the stabilizer of the product polynomial consists of diagonal matrices. -/

open Matrix Finset Set MvPolynomial
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

private theorem zero_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (zero : ∀ v, ∏ i, (A *ᵥ v) i = 0) : ∃ i, ∀ j, A i j = 0 := by
  have eq : productPolynomial A = 0 := MvPolynomial.funext fun v => by simp [eval_product,zero]
  obtain ⟨i,_,h⟩ := Finset.prod_eq_zero_iff.mp eq
  refine ⟨i,fun j => ?_⟩
  have e := congrArg (eval (Pi.single j (1:ℝ))) h
  simpa only [eval_row,map_zero,mulVec_single_one,Matrix.col_apply] using e

theorem diagonal_of_product {n : ℕ} (A : SL(n,ℝ)) (diag : ∀ i, A.val i i ≠ 0)
    (prod : ∀ v : Fin n → ℝ, ∏ i, (A.val *ᵥ v) i = ∏ i, v i) :
    A ∈ SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ := by
  apply (mem_diagonal_iff A).mpr
  intro i k ik
  let M : Matrix (Fin n) (Fin n) ℝ := fun a j => if j = i then 0 else A.val a j
  have vanish (v : Fin n → ℝ) : ∏ a, (M *ᵥ v) a = 0 := by
    let w (j : Fin n) := if j = i then (0:ℝ) else v j
    have eq : M *ᵥ v = A.val *ᵥ w := by
      funext a
      change ∑ j, M a j * v j = ∑ j, A.val a j * w j
      apply Finset.sum_congr rfl
      intro j _
      by_cases e : j = i <;> simp [M,w,e]
    rw [eq,prod]
    exact Finset.prod_eq_zero (mem_univ i) (by simp [w])
  obtain ⟨a,ha⟩ := zero_row M vanish
  have ai : a = i := by
    by_contra ne
    exact diag a (by simpa [M,ne] using ha a)
  subst a
  simpa [M,Ne.symm ik] using ha k

theorem relative_diagonal {n : ℕ} (g h : SL(n,ℝ))
    (diag : ∀ i, (g * h⁻¹).val i i ≠ 0)
    (eq : productPolynomial g.val = productPolynomial h.val) :
    g * h⁻¹ ∈ SpecialLinearGroup.diagonalSubgroup (Fin n) ℝ := by
  apply diagonal_of_product _ diag
  intro v
  have e := congrArg (eval ((h⁻¹ : SL(n,ℝ)).val *ᵥ v)) eq
  simp only [eval_product,mulVec_mulVec] at e
  have one : h.val * (h⁻¹ : SL(n,ℝ)).val = 1 :=
    congrArg (fun a : SL(n,ℝ) => a.val) (mul_inv_cancel h)
  rw [one,one_mulVec] at e
  exact e

#print axioms Margulis.ProductMinimum.relative_diagonal

end Margulis.ProductMinimum
