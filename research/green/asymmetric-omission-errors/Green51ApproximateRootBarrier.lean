import Green51MaskEntropyBudget
import Green51NearCompleteRootCount

/-! # A finite exponential bound for omissions represented up to a specified edit error -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
open scoped Classical Pointwise BigOperators

namespace Green51MaskApproximation

theorem finite_barrier {n d e h : ℕ} {q C η : ℝ} (qp : 1 ≤ q) (cp : 1 ≤ C) (ep : 0 < η)
    (qsize : q^2 ≤ (Fintype.card (Cube n) : ℝ)) (budget : (d+e : ℕ) ≤ C*q) (hroom : (h : ℝ) ≤ C*q)
    (small : 8*η*C^3 ≤ exp (-(C^2))) (step : η*C ≤ 1)
    (large : 4*(C+1) ≤ exp (-(C^2))*q) :
    let N := Fintype.card (Cube n)
    (table n d e h : ℝ)/((N-1).choose d : ℝ) ≤
      ((d+e+1 : ℕ) : ℝ)*(e+1 : ℕ)*(2*exp (-(η*exp (-(C^2))/8)*q))*(N : ℝ)^(2*e+1) := by
  let N := Fintype.card (Cube n)
  let a := exp (-(C^2))
  have ap : 0 ≤ a := (exp_pos _).le
  have a1 : a ≤ 1 := by simpa only [exp_zero] using (exp_le_exp.mpr (neg_nonpos.mpr (sq_nonneg C)))
  have np : 0 ≤ (N : ℝ) := by positivity
  have qpos : 0 < q := by linarith
  have holes : 4*(((d+e : ℕ) : ℝ)+1) ≤ a*N := by
    calc _ ≤ (4*(C+1))*q := by nlinarith only [budget,qp]
         _ ≤ (a*q)*q := mul_le_mul_of_nonneg_right large qpos.le
         _ = a*q^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left qsize ap
  have nz : 4*(d+e)+4 ≤ N := by
    have z := holes.trans ((mul_le_mul_of_nonneg_right a1 np).trans_eq (one_mul _))
    exact_mod_cast (show 4*(((d+e : ℕ) : ℝ))+4 ≤ (N : ℝ) by linarith only [z])
  have hole_bound : 4*((h : ℝ)+1) ≤ a*N := by
    calc _ ≤ (4*(C+1))*q := by nlinarith only [hroom,qp]
         _ ≤ (a*q)*q := mul_le_mul_of_nonneg_right large qpos.le
         _ = a*q^2 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left qsize ap
  apply catalogue_fraction (by positivity) (by change 2*(d+e)<N;omega)
  intro j hj
  have r4 : 4*j ≤ N := by omega
  have pos : 0 < ((Green51UniformSliceSpectrum.slice n j).card : ℝ) := by
    rw [slice_card];exact_mod_cast Nat.choose_pos (show j ≤ N by omega)
  have prob := scaled_slice_tail (s := j) (u := h) qpos cp ep qsize r4
    ((Nat.cast_le.mpr hj).trans budget) small step hole_bound
  simpa only [slice_card] using (div_le_iff₀ pos).mp prob

theorem linear_slack (A : ℝ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,A*((n : ℝ)+1) ≤ ε*(sqrt 2)^n := by
  have two : 1 < sqrt 2 := Real.one_lt_sqrt_two
  have first : Filter.Tendsto (fun n : ℕ => (n : ℝ)/(sqrt 2)^n) Filter.atTop (nhds 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 two
  have second := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt two)
  have both := (first.add second).const_mul A
  rw [add_zero,mul_zero] at both
  filter_upwards [both.eventually_lt_const pos] with n hn
  change A*((n : ℝ)/(sqrt 2)^n+1/(sqrt 2)^n) < ε at hn
  rw [←add_div,←mul_div_assoc] at hn
  exact ((div_lt_iff₀ (pow_pos (by linarith : 0 < sqrt 2) n)).mp hn).le

end Green51MaskApproximation

#print axioms Green51MaskApproximation.finite_barrier
#print axioms Green51MaskApproximation.linear_slack
