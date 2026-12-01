import Green51BinaryRankLimitBounds

/-! # exact finite sum of the failure probabilities for rectangular binary matrices -/

open scoped Pointwise

open Finset Green51ConditionalPlaneRanks
open scoped BigOperators

namespace Green51CubicStoppingTimes

theorem product_end (b d : ℕ) :
    finiteProduct b (d+1)=finiteProduct b d*(1-(1/2:ℝ)^(b+1+d)) := by
  simp only [finiteProduct,prod_range_succ]

theorem product_start (b d : ℕ) :
    finiteProduct b (d+1)=(1-(1/2:ℝ)^(b+1))*finiteProduct (b+1) d := by
  unfold finiteProduct
  rw [prod_range_succ']
  simp only [Nat.add_zero,Nat.add_succ,Nat.succ_add]
  ring

theorem last_defect (b d : ℕ) :
    (finiteProduct (b+1) d-finiteProduct (b+1) (d+1))*((2:ℝ)^(d+1)-1)=
      finiteProduct (b+1) (d+1)-finiteProduct b (d+1) := by
  rw [product_start b d,product_end (b+1) d,show b+1+1+d=b+1+(d+1) by omega,pow_add]
  rw [one_div_pow (2:ℝ) (d+1)]
  field_simp
  <;> ring

theorem first_defect (d : ℕ) :
    (finiteProduct 0 d-finiteProduct 0 (d+1))*((2:ℝ)^(d+1)-1)=finiteProduct 0 (d+1) := by
  rw [product_end,show 0+1+d=d+1 by omega,one_div_pow]
  field_simp
  <;> ring

theorem defect_column (b d : ℕ) :
    (∑ k∈range (b+1),(finiteProduct k d-finiteProduct k (d+1)))*((2:ℝ)^(d+1)-1)=finiteProduct b (d+1) := by
  induction b with
  | zero => simpa only [Nat.zero_add,sum_range_one] using first_defect d
  | succ b ih =>
    rw [sum_range_succ,add_mul,ih,last_defect]
    ring

theorem finite_delay (b d : ℕ) :
    ∑ k∈range (b+1),(1-finiteProduct k d)=
      ∑ i∈range d,finiteProduct b (i+1)/((2:ℝ)^(i+1)-1) := by
  induction d with
  | zero => simp [finiteProduct]
  | succ d ih =>
    have nz : (2:ℝ)^(d+1)-1≠0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))
    have step := (eq_div_iff nz).mpr (defect_column b d)
    rw [sum_range_succ (fun i => finiteProduct b (i+1)/((2:ℝ)^(i+1)-1)) d,←ih,←step,←sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring

end Green51CubicStoppingTimes

#print axioms Green51CubicStoppingTimes.product_end
#print axioms Green51CubicStoppingTimes.product_start
#print axioms Green51CubicStoppingTimes.last_defect
#print axioms Green51CubicStoppingTimes.first_defect
#print axioms Green51CubicStoppingTimes.defect_column
#print axioms Green51CubicStoppingTimes.finite_delay
