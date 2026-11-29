import Green51RadialCubeFamilies
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # The exponential moment and two-sided tail of the Hamming weight -/

open scoped Pointwise

namespace Green51PopularLayers

open Finset Real
open scoped BigOperators

theorem signed_moment (n : ℕ) (t : ℝ) :
    ∑ i ∈ range (n+1), (n.choose i : ℝ) * exp (t * (2*(i:ℝ)-n)) =
      (2 * cosh t)^n := by
  rw [show 2 * cosh t = exp t + exp (-t) by rw [Real.cosh_eq]; ring, add_pow]
  apply sum_congr rfl
  intro i hi
  have inside : i ≤ n := by simpa using mem_range.mp hi
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  rw [mul_comm (n.choose i : ℝ)]
  congr 2
  rw [Nat.cast_sub inside]
  ring

theorem upper_tail (n : ℕ) (w : ℕ) {t : ℝ} (non : 0 ≤ t) :
    (∑ i ∈ (range (n+1)).filter (fun i => n+w < 2*i), (n.choose i:ℝ)) *
       exp (t*w) ≤ (2:ℝ)^n * exp (n*t^2/2) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ (range (n+1)).filter (fun i => n+w < 2*i),
        (n.choose i : ℝ) * exp (t*(2*(i:ℝ)-n)) := by
      apply sum_le_sum
      intro i hi
      have h : (n:ℝ)+w ≤ 2*i := by exact_mod_cast (mem_filter.mp hi).2.le
      gcongr
      linarith
    _ ≤ ∑ i ∈ range (n+1), (n.choose i : ℝ) * exp (t*(2*(i:ℝ)-n)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = (2 * cosh t)^n := signed_moment n t
    _ ≤ (2 * exp (t^2/2))^n := by gcongr; exact cosh_le_exp_half_sq t
    _ = _ := by rw [mul_pow, ← exp_nat_mul]; congr 2; ring

theorem lower_tail (n w : ℕ) {t : ℝ} (non : 0 ≤ t) :
    (∑ i ∈ (range (n+1)).filter (fun i => 2*i+w < n), (n.choose i:ℝ)) *
       exp (t*w) ≤ (2:ℝ)^n * exp (n*t^2/2) := by
  rw [sum_mul]
  calc
    _ ≤ ∑ i ∈ (range (n+1)).filter (fun i => 2*i+w < n),
        (n.choose i : ℝ) * exp ((-t)*(2*(i:ℝ)-n)) := by
      apply sum_le_sum
      intro i hi
      have h : 2*(i:ℝ)+w ≤ n := by exact_mod_cast (mem_filter.mp hi).2.le
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg non (show 0 ≤ (n:ℝ)-2*i-w by linarith)]
    _ ≤ ∑ i ∈ range (n+1), (n.choose i : ℝ) * exp ((-t)*(2*(i:ℝ)-n)) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros; positivity)
    _ = (2 * cosh (-t))^n := signed_moment n (-t)
    _ ≤ (2 * exp (t^2/2))^n := by rw [cosh_neg]; gcongr; exact cosh_le_exp_half_sq t
    _ = _ := by rw [mul_pow, ← exp_nat_mul]; congr 2; ring

end Green51PopularLayers

#print axioms Green51PopularLayers.signed_moment
#print axioms Green51PopularLayers.upper_tail
#print axioms Green51PopularLayers.lower_tail
