import Mathlib

/-! Common transcendental evaluations of increasing polynomial degrees
are linearly independent, even when the common base varies by prefix. -/

namespace Green87IncreasingPolynomialEvaluations

open Finset Polynomial

theorem independent (p : ℕ → ℝ)
    (cert : ∀ K, ∃ (x : ℝ) (P : ℕ → ℚ[X]), Transcendental ℚ x ∧
      (∀ i ≤ K, aeval x (P i)=p i) ∧ (∀ i ≤ K, P i ≠ 0) ∧
      (∀ i j, i < j → j ≤ K → (P i).natDegree < (P j).natDegree)) :
    LinearIndependent ℚ p := by
  classical
  apply linearIndependent_iff'.mpr
  intro S c eq i hi
  by_contra h
  let T := S.filter (fun j => c j≠0)
  have any : T.Nonempty := ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
  let m := T.max' any
  have hm : m∈T := T.max'_mem any
  have bound (j) (hj : j∈T) : j ≤ m := T.le_max' j hj
  have restrict : ∑ j∈T,c j • p j=∑ j∈S,c j • p j := by
    apply sum_subset (filter_subset _ _)
    intro j hs hj
    have zero : c j=0 := by_contra (fun nz => hj (mem_filter.mpr ⟨hs,nz⟩))
    simp [zero]
  obtain ⟨x,P,trans,ev,nz,incr⟩ := cert m
  have poly : ∑ j∈T, c j • P j=0 := by
    apply (transcendental_iff_injective.mp trans)
    simp only [map_sum,map_smul,map_zero]
    calc
      _=∑ j∈T,c j • p j := sum_congr rfl (fun j hj => by rw [ev j (bound j hj)])
      _=0 := restrict.trans eq
  have top := congrArg (fun v : ℚ[X] => v.coeff (P m).natDegree) poly
  rw [finsetSum_coeff,coeff_zero,Finset.sum_eq_single m] at top
  · have cnz := (mem_filter.mp hm).2
    have nonzero := leadingCoeff_ne_zero.mpr (nz m le_rfl)
    simpa [coeff_smul,smul_eq_mul,coeff_natDegree,cnz,nonzero] using top
  · intro j hj diff
    rw [coeff_smul,coeff_eq_zero_of_natDegree_lt (incr j m (lt_of_le_of_ne (bound j hj) diff) le_rfl),smul_zero]
  · exact fun out => (out hm).elim

end Green87IncreasingPolynomialEvaluations

#print axioms Green87IncreasingPolynomialEvaluations.independent
