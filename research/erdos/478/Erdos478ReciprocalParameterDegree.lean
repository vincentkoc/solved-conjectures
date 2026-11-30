import Erdos478ReciprocalNumerators
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! A pole parameter constrained by the first reciprocal row generates a small extension. -/
namespace Erdos478.ProjectiveErasures
open Finset Polynomial IntermediateField
noncomputable section

theorem numerator_degree {K : Type*} [Field K] {s : ℕ} (a : Fin s → ℤ) (x : Fin s → K) :
    (numerator a x).natDegree ≤ s := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine (natDegree_mul_le.trans ?_)
  rw [natDegree_C,zero_add]
  apply (natDegree_prod_le _ _).trans
  simp only [natDegree_X_add_C,Finset.sum_const,smul_eq_mul,mul_one]
  exact (card_le_card (erase_subset _ _)).trans_eq (by simp)

theorem parameter_degree {F K : Type*} [Field F] [Field K] [Algebra F K] [CharZero F]
    {s : ℕ} (a : Fin s → ℤ) (x : Fin s → F) (distinct : Function.Injective x)
    (non : a ≠ 0) (t : K)
    (root : ((X * numerator a (fun i => algebraMap F K (x i))).eval t) = 0) :
    (minpoly F t).natDegree ≤ s+1 := by
  let f : F[X] := X * numerator a x
  have nz : f ≠ 0 := mul_ne_zero X_ne_zero (numerator_ne_zero a x non distinct)
  have van : aeval t f = 0 := by
    rw [aeval_def,←eval_map]
    simpa only [f,Polynomial.map_mul,map_X,map_numerator] using root
  exact (natDegree_le_of_dvd (minpoly.dvd F t van) nz).trans
    (natDegree_mul_le.trans (by simpa [Nat.add_comm] using Nat.add_le_add_right (numerator_degree a x) 1))

theorem outside_parameter_field {F K : Type*} [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] (t y : K) (h : (minpoly F t).natDegree < (minpoly F y).natDegree) :
    y ∉ F⟮t⟯ := by
  intro mem
  have sub : F⟮y⟯ ≤ F⟮t⟯ := adjoin_simple_le_iff.mpr mem
  have le := LinearMap.finrank_le_finrank_of_injective (f:=(inclusion sub).toLinearMap)
    (inclusion_injective sub)
  rw [adjoin.finrank (.of_finite F y),adjoin.finrank (.of_finite F t)] at le
  omega

#print axioms numerator_degree
#print axioms parameter_degree
#print axioms outside_parameter_field
end
end Erdos478.ProjectiveErasures
