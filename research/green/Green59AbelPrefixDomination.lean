import Mathlib

/-! Prefix domination for decreasing weights and a discrete square-root estimate. -/
namespace Green59AbelPrefixDomination
open Finset Real

theorem weighted {f g w : ℕ → ℝ} (w0 : ∀ i, 0 ≤ w i) (down : Antitone w)
    (hprefix : ∀ n, ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, g i) (n : ℕ) :
    ∑ i ∈ range n, w i * f i ≤ ∑ i ∈ range n, w i * g i := by
  have a := Finset.sum_range_by_parts w f n
  have b := Finset.sum_range_by_parts w g n
  simp only [smul_eq_mul] at a b
  rw [a,b]
  apply sub_le_sub (mul_le_mul_of_nonneg_left (hprefix n) (w0 _))
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonpos_left (hprefix _) (sub_nonpos.mpr (down (Nat.le_succ i)))

theorem reciprocal_step (n : ℕ) :
    1 / sqrt ((n:ℝ)+1) ≤ 2*(sqrt ((n:ℝ)+1)-sqrt n) := by
  have h := sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have l := sq_sqrt (show 0 ≤ (n:ℝ) by positivity)
  apply (div_le_iff₀ (sqrt_pos_of_pos (by positivity))).mpr
  nlinarith only [sq_nonneg (sqrt ((n:ℝ)+1)-sqrt n),h,l]

theorem reciprocal_sum (n : ℕ) : ∑ i ∈ range n, 1 / sqrt ((i:ℝ)+1) ≤ 2*sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih,reciprocal_step n]

#print axioms Green59AbelPrefixDomination.weighted
#print axioms Green59AbelPrefixDomination.reciprocal_step
#print axioms Green59AbelPrefixDomination.reciprocal_sum
end Green59AbelPrefixDomination
