import Mathlib

open Finset Polynomial
namespace AgrawalConjecture.HarmonicPeriods

variable {F : Type*} [Field F]

/-- Polynomial with consecutive roots spaced by the chosen stride. -/
noncomputable def block (a : F) : ℕ → F[X]
  | 0 => 1
  | k+1 => block a k * (X + C (k*a))

private theorem block_monic (a : F) (k : ℕ) : (block a k).Monic := by
  induction k with
  | zero => exact monic_one
  | succ k ih => exact ih.mul (monic_X_add_C _)

private theorem block_degree (a : F) (k : ℕ) : (block a k).natDegree = k := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block,natDegree_mul (block_monic a k).ne_zero (monic_X_add_C _).ne_zero,
      natDegree_X_add_C,ih]

theorem derivative_eval (a x : F) (k : ℕ) (hn : ∀ i < k, x+i*a ≠ 0) :
    (block a k).derivative.eval x =
      (block a k).eval x * ∑ i ∈ range k, (x+i*a)⁻¹ := by
  induction k with
  | zero => simp [block]
  | succ k ih =>
    rw [block,derivative_mul,eval_add,eval_mul,eval_mul,ih (fun i hi => hn i (by omega)),
      sum_range_succ]
    simp only [derivative_add,derivative_X,derivative_C,add_zero,eval_one,mul_one,
      eval_add,eval_X,eval_C,eval_mul]
    have unit := mul_inv_cancel₀ (hn k (by omega))
    linear_combination -(block a k).eval x * unit

/-- Distinct starts of zero reciprocal blocks are roots of one nonzero derivative. -/
theorem zero_blocks_bound (a : F) (s : Finset F) {k : ℕ} (hk : (k : F) ≠ 0)
    (hn : ∀ x ∈ s, ∀ i < k, x+i*a ≠ 0)
    (hz : ∀ x ∈ s, ∑ i ∈ range k, (x+i*a)⁻¹ = 0) : s.card ≤ k-1 := by
  have pos : 0 < k := by by_contra! h; simp [show k=0 by omega] at hk
  have deriv : (block a k).derivative ≠ 0 := by
    intro h
    have c := congrArg (fun f : F[X] => f.coeff (k-1)) h
    rw [coeff_derivative,show k-1+1=k by omega] at c
    have leading : (block a k).coeff k = 1 := by
      simpa [leadingCoeff,block_degree] using (block_monic a k).leadingCoeff
    have step : (↑(k-1) : F)+1 = (k : F) := by rw [← Nat.cast_one (R := F), ← Nat.cast_add, show k-1+1=k by omega]
    exact hk (by simpa [leading,step] using c)
  refine (card_le_degree_of_subset_roots (p := (block a k).derivative) ?_).trans ?_
  · intro x hx
    rw [mem_roots deriv, IsRoot,derivative_eval a x k (hn x hx),hz x hx,mul_zero]
  · simpa [block_degree] using natDegree_derivative_le (block a k)

#print axioms AgrawalConjecture.HarmonicPeriods.derivative_eval
#print axioms AgrawalConjecture.HarmonicPeriods.zero_blocks_bound
end AgrawalConjecture.HarmonicPeriods
