import Green51IndependentWindowBounds

/-! # Full divisor spectra with probability approaching one under independent reciprocal prime sampling -/

open scoped Pointwise

namespace Green51PrimeTupleSpectra

open Finset Filter
open scoped Classical BigOperators Topology

noncomputable def failure (r X : ℕ) : ℝ :=
  expect (sampleWeight X) (fun x : Fin r→↥X.primesLE => if Captures r (∏ i,(x i).val) then 0 else 1)

theorem failure_nonneg (r X : ℕ) : 0≤failure r X := by
  apply sum_nonneg
  intro x _
  apply mul_nonneg (prod_nonneg fun i _ => weight_nonneg X (x i))
  change 0 ≤ (if Captures r (∏ i,(x i).val) then (0:ℝ) else 1)
  split_ifs <;> norm_num

theorem finite_failure {r X : ℕ} (rp : 0<r) (large : 2≤X) :
    failure r X ≤ (r:ℝ)^2*((mass (testCutoff r)+2*(r+1))/mass X) := by
  let wt := fun (x : Fin r→↥X.primesLE) => ∏ i, sampleWeight X (x i)
  have cap (x : Fin r→↥X.primesLE) :
      (if Captures r (∏ i,(x i).val) then (0:ℝ) else 1) ≤ ∑ i, ∑ j, alarm x i j := by
    by_cases h : Captures r (∏ i,(x i).val)
    · rw [if_pos h]; exact sum_nonneg fun i _ => sum_nonneg fun j _ => alarm_nonneg x i j
    · obtain ⟨i,j,eq⟩ := alarm_witness rp x h
      rw [if_neg h,←eq]
      exact (single_le_sum (f:=alarm x i) (fun j _ => alarm_nonneg x i j) (mem_univ j)).trans
        (single_le_sum (f:=fun i => ∑ j, alarm x i j) (fun i _ => sum_nonneg fun j _ => alarm_nonneg x i j) (mem_univ i))
  calc
    failure r X ≤ ∑ x, wt x*(∑ i, ∑ j, alarm x i j) := sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (cap x) (prod_nonneg fun i _ => weight_nonneg X (x i))
    _ = ∑ i : Fin r, ∑ j : Fin r, expect (sampleWeight X) (fun x => alarm x i j) := by
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      rfl
    _ ≤ ∑ _ : Fin r, ∑ _ : Fin r, (mass (testCutoff r)+2*(r+1))/mass X :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => mean_alarm large i j
    _ = _ := by simp; ring

theorem reciprocal_prime_limit {r : ℕ} (rp : 0<r) : Tendsto (failure r) atTop (𝓝 0) := by
  have hi : Tendsto (fun X : ℕ => (r:ℝ)^2*((mass (testCutoff r)+2*(r+1))/mass X)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=(r:ℝ)^2)).mul
      ((tendsto_const_nhds (x:=mass (testCutoff r)+2*(r+1 : ℝ))).div_atTop mass_grows)
  apply squeeze_zero' (Eventually.of_forall fun X => failure_nonneg r X) _ hi
  filter_upwards [eventually_ge_atTop 2] with X hx
  exact finite_failure rp hx

end Green51PrimeTupleSpectra

#print axioms Green51PrimeTupleSpectra.failure
#print axioms Green51PrimeTupleSpectra.failure_nonneg
#print axioms Green51PrimeTupleSpectra.finite_failure
#print axioms Green51PrimeTupleSpectra.reciprocal_prime_limit
