import Green51MaskEntropyBudget

/-! # A binomial bound for deleting a small fraction of the missing sums -/

open scoped Pointwise

open Finset Real
open scoped BigOperators

namespace Green51MaskApproximation

theorem deletion_budget {T : ℝ} (one : 1 ≤ T) {v f : ℕ} (fit : f ≤ v) :
    ((∑ i ∈ range (f+1),v.choose i : ℕ) : ℝ) ≤ exp (T*f+v/T) := by
  have pos : 0 < T := by linarith
  let w := T⁻¹
  have wp : 0 < w := inv_pos.mpr pos
  have h (i : ℕ) (hi : i ∈ range (f+1)) :
      (v.choose i : ℝ) ≤ T^f*(w^i*(v.choose i : ℝ)) := by
    have small : T^i ≤ T^f := pow_le_pow_right₀ one (Nat.le_of_lt_succ (mem_range.mp hi))
    calc _ = T^i*(w^i*(v.choose i : ℝ)) := by dsimp [w];rw [←mul_assoc,←mul_pow,mul_inv_cancel₀ pos.ne',one_pow,one_mul]
         _ ≤ _ := mul_le_mul_of_nonneg_right small (by positivity)
  have weighted : ∑ i ∈ range (f+1),w^i*(v.choose i : ℝ) ≤ (w+1)^v := by
    rw [add_pow];simp only [one_pow,mul_one]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ fit)) (fun i _ _ => by positivity)
  have texp : T ≤ exp T := by linarith only [add_one_le_exp T]
  calc _ = ∑ i ∈ range (f+1),(v.choose i : ℝ) := by push_cast;rfl
       _ ≤ ∑ i ∈ range (f+1),T^f*(w^i*(v.choose i : ℝ)) := sum_le_sum h
       _ = _ := (mul_sum ..).symm
       _ ≤ T^f*(w+1)^v := mul_le_mul_of_nonneg_left weighted (by positivity)
       _ ≤ (exp T)^f*(exp w)^v := mul_le_mul (pow_le_pow_left₀ pos.le texp _)
           (pow_le_pow_left₀ (by positivity) (add_one_le_exp w) _) (by positivity) (by positivity)
       _ = _ := by rw [←exp_nat_mul,←exp_nat_mul,←exp_add];congr 1;dsimp [w];ring

end Green51MaskApproximation

#print axioms Green51MaskApproximation.deletion_budget
