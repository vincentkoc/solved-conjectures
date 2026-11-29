import Green51SparseCoverFromCounts

/-! # A finite squared size bound for the extracted subbasis -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularLayers
open scoped Classical Pointwise
namespace Green51SparseExtraction

theorem square_budget {n : ℕ} (A D : Finset (Cube n)) {s : ℝ} (hs : 0<s)
    (rich : ∀ z∈D,s ≤ (representatives A z).card) :
    ∃ C ⊆ A,D⊆C+C ∧ s*(((C.card-1:ℕ):ℝ))^2 ≤ 2*((n:ℝ)+1)*(A.card:ℝ)^2 := by
  obtain ⟨C,inA,inside,small⟩ := sparse_from_counts A D hs rich
  refine ⟨C,inA,inside,?_⟩
  by_cases zero : C.card=0
  · simp [zero];positivity
  · have pos : 1 ≤ C.card := by omega
    have upper : ((C.card-1:ℕ):ℝ) ≤ (A.card:ℝ)*sqrt (2*((n:ℝ)+1)/s) := by
      rw [Nat.cast_sub pos,Nat.cast_one]
      linarith
    have squared := pow_le_pow_left₀ (show 0 ≤ ((C.card-1:ℕ):ℝ) by positivity) upper 2
    rw [mul_pow,Real.sq_sqrt (by positivity)] at squared
    refine (mul_le_mul_of_nonneg_left squared hs.le).trans_eq ?_
    field_simp

end Green51SparseExtraction

#print axioms Green51SparseExtraction.square_budget
