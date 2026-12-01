import WeighingAmicableBlocks
import FormalConjectures.Wikipedia.WeighingMatrix

/-! An amicable family of all weights at each dyadic order. -/

set_option pp.fullNames true

open Matrix
namespace WeighingMatrix.DyadicFamilies

def Family (I : Type*) [Fintype I] [DecidableEq I] (v : ℕ) :=
  ∃ H : Matrix I I ℤ, Weighs v H ∧
    ∀ w ≤ v, ∃ A : Matrix I I ℤ, Weighs w A ∧ Amicable A H

theorem double_family {I : Type*} [Fintype I] [DecidableEq I] {v : ℕ} (h : Family I v) :
    Family (I ⊕ I) (v+v) := by
  obtain ⟨H,hH,all⟩ := h
  refine ⟨topBlock H,top_block hH,?_⟩
  intro w le
  by_cases small : w≤v
  · obtain ⟨A,wa,pair⟩ := all w small
    exact ⟨lowBlock A,low_block wa pair⟩
  · obtain ⟨A,wa,pair⟩ := all (w-v) (by omega)
    exact ⟨middleBlock A H,by simpa only [show w-v+v=w by omega] using middle_block wa hH pair⟩

theorem reindex_weight {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : J ≃ I) {A : Matrix I I ℤ} {w : ℕ} (ha : Weighs w A) : Weighs w (A.submatrix e e) := by
  refine ⟨fun i j => ha.1 (e i) (e j),?_⟩
  change A.submatrix e e * Aᵀ.submatrix e e = _
  rw [submatrix_mul_equiv,ha.2]
  change (w:ℤ) • ((1 : Matrix I I ℤ).submatrix e e) = _
  rw [submatrix_one_equiv]

theorem reindex_family {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {v : ℕ} (e : J ≃ I) (fam : Family I v) : Family J v := by
  obtain ⟨H,hH,all⟩ := fam
  refine ⟨H.submatrix e e,reindex_weight e hH,?_⟩
  intro w le
  obtain ⟨A,hA,pair⟩ := all w le
  refine ⟨A.submatrix e e,reindex_weight e hA,?_⟩
  change A.submatrix e e * Hᵀ.submatrix e e = H.submatrix e e * Aᵀ.submatrix e e
  rw [submatrix_mul_equiv,submatrix_mul_equiv,pair]

theorem dyadic_family (k : ℕ) : Family (Fin (2^k)) (2^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨1,by exact WeighingMatrix.isWeighingMatrix_one 1,?_⟩
    intro w small
    interval_cases w
    · exact ⟨0,WeighingMatrix.isWeighingMatrix_zero 1,by simp [Amicable]⟩
    · exact ⟨1,WeighingMatrix.isWeighingMatrix_one 1,rfl⟩
  | succ k ih =>
    have h : 2^k+2^k=2^(k+1) := by rw [pow_succ];omega
    rw [←h]
    exact reindex_family finSumFinEquiv.symm (double_family ih)

theorem dyadic_all_weights (k w : ℕ) (le : w≤2^k) :
    ∃ A, IsWeighingMatrix (n:=2^k) w A := by
  obtain ⟨_,_,all⟩ := dyadic_family k
  obtain ⟨A,wa,_⟩ := all w le
  exact ⟨A,wa⟩

#print axioms WeighingMatrix.DyadicFamilies.double_family
#print axioms WeighingMatrix.DyadicFamilies.reindex_weight
#print axioms WeighingMatrix.DyadicFamilies.reindex_family
#print axioms WeighingMatrix.DyadicFamilies.dyadic_family
#print axioms WeighingMatrix.DyadicFamilies.dyadic_all_weights
end WeighingMatrix.DyadicFamilies
