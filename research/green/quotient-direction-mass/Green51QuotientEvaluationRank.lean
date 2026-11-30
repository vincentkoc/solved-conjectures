import Green51QuotientColumnGenerators

/-! # Bounding the evaluation rank by occupied cosets and lost coordinates -/

open scoped Pointwise

open Finset Module Submodule Green53ParityThreshold Green51PolynomialWitnesses
open scoped BigOperators Classical
namespace Green51QuotientDirections

theorem quotient_rank {n : ℕ} (k : ℕ) (D : Finset (𝔽₂ n)) (W : Submodule F (𝔽₂ n)) :
    evaluationRank (k + 1) D ≤ (D.image W.mkQ).card + finrank F W * ∑ j ∈ range (k + 1),n.choose j := by
  classical
  obtain ⟨B,_,card,gen,_⟩ := exists_finset_span_eq_linearIndepOn F (W : Set (𝔽₂ n))
  simp only [span_eq] at card gen
  obtain ⟨U,budget,change'⟩ := derivative_span k B
  have comparison := fibre_rank D W.mkQ (column (k + 1)) U (by
    intro x _ y _ eq
    have step : x - y ∈ W := by rw [←W.ker_mkQ,LinearMap.mem_ker,map_sub,eq,sub_self]
    rw [←gen] at step
    simpa only [add_sub_cancel] using change' (x - y) step y)
  apply comparison.trans (Nat.add_le_add_left _ _)
  rw [card] at budget
  change _ ≤ finrank F (span F (W : Set (𝔽₂ n))) * _ at budget
  rw [Submodule.span_eq] at budget
  exact budget.trans (Nat.mul_le_mul_left _ (count_sites n k))

theorem monomial_count (n k : ℕ) (pos : 0 < n) :
    ∑ j ∈ range (k + 1),n.choose j ≤ (k + 1) * n ^ k := by
  calc _ ≤ ∑ _ ∈ range (k + 1),n ^ k := sum_le_sum (fun j hj =>
          (Nat.choose_le_pow n j).trans (Nat.pow_le_pow_right pos (by have := mem_range.mp hj;omega)))
       _ = _ := by simp

end Green51QuotientDirections

#print axioms Green51QuotientDirections.quotient_rank
#print axioms Green51QuotientDirections.monomial_count
