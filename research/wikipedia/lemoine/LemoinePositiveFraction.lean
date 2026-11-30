import LemoineRepresentationCounts
import Mathlib.Algebra.Order.Chebyshev

/-! # A finite first- and second-moment bound for popular values -/

open Finset
namespace Lemoine.RepresentationCounts

theorem many_large_values (T : Finset ℕ) (w : ℕ → ℝ) {X A C : ℝ}
    (xp : 0<X) (total : (T.card:ℝ) ≤ X)
    (first : X^2 ≤ A*∑ i ∈ T,w i)
    (second : (∑ i ∈ T,w i^2) ≤ C*X^3) :
    X ≤ 4*A^2*C*((T.filter fun i ↦ X≤2*A*w i).card:ℝ) := by
  classical
  let H := T.filter fun i ↦ X≤2*A*w i
  let L := T.filter fun i ↦ ¬X≤2*A*w i
  have sizeL : (L.card:ℝ) ≤ T.card := by exact_mod_cast (card_le_card (filter_subset ..) : L.card ≤ T.card)
  have small : (2*A)*(∑ i ∈ L,w i) ≤ X^2 := by
    rw [mul_sum]
    calc
      _ ≤ ∑ _i ∈ L,X := sum_le_sum (fun i hi ↦ (lt_of_not_ge (mem_filter.mp hi).2).le)
      _ = (L.card:ℝ)*X := by simp
      _ ≤ X*X := mul_le_mul_of_nonneg_right
        (sizeL.trans total) xp.le
      _ = _ := by ring
  have split : (∑ i ∈ H,w i)+(∑ i ∈ L,w i)=∑ i ∈ T,w i := sum_filter_add_sum_filter_not ..
  rw [←split] at first
  have mass : X^2 ≤ 2*A*(∑ i ∈ H,w i) := by linarith only [first,small]
  have cs : (∑ i ∈ H,w i)^2 ≤ (H.card:ℝ)*∑ i ∈ H,w i^2 := sq_sum_le_card_mul_sum_sq
  have squares : (∑ i ∈ H,w i^2) ≤ C*X^3 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun i _ _ ↦ sq_nonneg (w i))).trans second
  have b := cs.trans (mul_le_mul_of_nonneg_left squares (Nat.cast_nonneg H.card))
  have c := mul_le_mul_of_nonneg_left b (by positivity : (0:ℝ)≤(2*A)^2)
  apply le_of_mul_le_mul_right (a:=X^3) _ (pow_pos xp 3)
  calc
    X*X^3 = (X^2)^2 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg X) mass 2
    _ = (2*A)^2*(∑ i ∈ H,w i)^2 := by ring
    _ ≤ _ := c
    _ = _ := by dsimp [H]; ring

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.many_large_values
