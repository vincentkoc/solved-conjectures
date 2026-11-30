import MargulisProductSpectrum

/-! A fixed finite set of integral vectors determines the product of the rows of a matrix. -/

open Matrix Set Finset MvPolynomial
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

noncomputable def rowPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : MvPolynomial (Fin n) ℝ :=
  ∑ j, C (A i j) * X j

noncomputable def productPolynomial {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∏ i, rowPolynomial A i

theorem eval_row {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (v : Fin n → ℝ) :
    eval v (rowPolynomial A i) = (A *ᵥ v) i := by
  simp [rowPolynomial,mulVec,dotProduct]

theorem eval_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    eval v (productPolynomial A) = ∏ i, (A *ᵥ v) i := by
  simp [productPolynomial,eval_row]

theorem product_degree {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (productPolynomial A).totalDegree ≤ n := by
  have row (i : Fin n) : (rowPolynomial A i).totalDegree ≤ 1 := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_mul ..).trans (by simp)
  calc
    _ ≤ ∑ i, (rowPolynomial A i).totalDegree := MvPolynomial.totalDegree_finsetProd ..
    _ ≤ ∑ _i : Fin n, 1 := Finset.sum_le_sum fun i _ => row i
    _ = _ := by simp

theorem finite_polynomial_tests (n D : ℕ) :
    ∃ Z : Finset (Fin n → ℤ), ∀ (P Q : MvPolynomial (Fin n) ℝ),
      P.totalDegree ≤ D → Q.totalDegree ≤ D →
      (∀ z ∈ Z, eval (castVec z) P = eval (castVec z) Q) → P = Q := by
  classical
  let E := restrictTotalDegree (Fin n) ℝ D
  let ev (z : Fin n → ℤ) : Module.Dual ℝ E :=
    (aeval (castVec z)).toLinearMap.comp E.subtype
  obtain ⟨family,hfam,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range ev)
  choose test htest using hfam
  refine ⟨univ.image test,?_⟩
  intro P Q hp hq eq
  let p : E := ⟨P,(mem_restrictTotalDegree _ _ _).mpr hp⟩
  let q : E := ⟨Q,(mem_restrictTotalDegree _ _ _).mpr hq⟩
  let ker := LinearMap.ker (Module.Dual.eval ℝ E (p-q))
  have sub : Submodule.span ℝ (range ev) ≤ ker := by
    rw [← span,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rw [← htest i]
    change eval (castVec (test i)) (P-Q) = 0
    rw [map_sub,eq _ (Finset.mem_image_of_mem _ (mem_univ _)),sub_self]
  have all (z : Fin n → ℤ) : eval (castVec z) P = eval (castVec z) Q := by
    have h := sub (Submodule.subset_span (mem_range_self z))
    change eval (castVec z) (P-Q) = 0 at h
    rwa [map_sub,sub_eq_zero] at h
  apply MvPolynomial.funext_set (fun _ : Fin n => Set.range ((↑) : ℤ → ℝ))
    (fun _ => Set.infinite_range_of_injective Int.cast_injective)
  intro x hx
  have h (i : Fin n) := hx i (Set.mem_univ _)
  choose z hz using h
  have e : castVec z = x := funext hz
  simpa only [e] using all z

#print axioms Margulis.ProductMinimum.finite_polynomial_tests

end Margulis.ProductMinimum
