import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Fourth-order Gaussian comparison for a product of cosines -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset

theorem cosine_error (t : ℝ) (ht : |t|≤1) : |Real.cos t-Real.exp (-t^2/2)| ≤ |t|^4 := by
  have ts : t^2≤1 := by nlinarith [sq_abs t,mul_self_le_mul_self (abs_nonneg t) ht]
  have nb : ‖-t^2/2‖≤1 := by rw [Real.norm_eq_abs,abs_of_nonpos (by nlinarith [sq_nonneg t] : -t^2/2≤0)]; linarith
  have e := Real.norm_exp_sub_one_sub_id_le nb
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (by nlinarith [sq_nonneg t] : -t^2/2≤0)] at e
  have ec : |(1-t^2/2)-Real.exp (-t^2/2)| ≤ (t^2/2)^2 := by
    rw [abs_sub_comm]
    convert e using 1 <;> congr 1 <;> ring
  calc
    _ ≤ |Real.cos t-(1-t^2/2)|+|(1-t^2/2)-Real.exp (-t^2/2)| := abs_sub_le _ _ _
    _ ≤ |t|^4*(5/96)+(t^2/2)^2 := add_le_add (Real.cos_bound ht) ec
    _ ≤ _ := by nlinarith [sq_abs t,sq_nonneg (t^2),sq_nonneg (|t|^2)]

theorem product_error {ι : Type*} (A : Finset ι) (t : ι → ℝ) :
    (∀ r∈A, |t r|≤1) →
    |(∏ r∈A,Real.cos (t r))-Real.exp (∑ r∈A,-(t r)^2/2)| ≤ ∑ r∈A,|t r|^4 := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert r A ra ih =>
    intro bound
    have prev := ih (fun x hx => bound x (mem_insert_of_mem hx))
    have both := cosine_error (t r) (bound r (mem_insert_self _ _))
    rw [prod_insert ra,sum_insert ra,sum_insert ra,Real.exp_add]
    let c := Real.cos (t r)
    let d := Real.exp (-(t r)^2/2)
    let P := ∏ x∈A,Real.cos (t x)
    let Q := Real.exp (∑ x∈A,-(t x)^2/2)
    have cu : |c|≤1 := Real.abs_cos_le_one _
    have qu : |Q|≤1 := by
      rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact sum_nonpos fun x _ => by nlinarith [sq_nonneg (t x)]
    change |c*P-d*Q|≤_
    calc
      _ = |(c-d)*Q+c*(P-Q)| := by congr 1; ring
      _ ≤ |c-d| * |Q|+|c| * |P-Q| := by simpa only [abs_mul] using abs_add_le ((c-d)*Q) (c*(P-Q))
      _ ≤ |c-d| * 1+1*|P-Q| := add_le_add
        (mul_le_mul_of_nonneg_left qu (abs_nonneg _)) (mul_le_mul_of_nonneg_right cu (abs_nonneg _))
      _ ≤ _ := by simpa only [one_mul,mul_one] using add_le_add both prev
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.cosine_error
#print axioms Green53WalshSyndromeCounts.product_error
