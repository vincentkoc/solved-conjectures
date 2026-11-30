import Erdos478PoissonAtomErrorBudget

/-! A factorial variation bound uniform over every finite schedule horizon. -/

namespace Erdos478.JointPoisson
open Finset Filter Topology

noncomputable def horizonCost (r : ℕ) := cost r * Real.exp 2

theorem cost_shift (r j : ℕ) : cost (j+r) ≤ cost r * ((2:ℝ)^j/j.factorial) := by
  have hd : (j.factorial:ℝ)*r.factorial ≤ (j+r).factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j r)
  have hp : 1≤(2:ℝ)^j := one_le_pow₀ (by norm_num)
  unfold cost
  calc
    _ ≤ ((2:ℝ)^(j+r)+1)/((j.factorial:ℝ)*r.factorial) := div_le_div_of_nonneg_left (by positivity) (by positivity) hd
    _ ≤ ((2:ℝ)^j*((2:ℝ)^r+1))/((j.factorial:ℝ)*r.factorial) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [pow_add,mul_add,mul_one]
      linarith
    _ = _ := by ring

theorem schedule_cost {f : ℕ → ℕ} (T r : ℕ)
    (above : ∀ i<T,r≤f i) (inj : Set.InjOn f (range T)) :
    ∑ i∈range T,cost (f i) ≤ horizonCost r := by
  let offset (i : ℕ) := f i-r
  have ho : Set.InjOn offset (range T) := by
    intro x hx y hy eq
    apply inj hx hy
    have hx' := above x (mem_range.mp hx)
    have hy' := above y (mem_range.mp hy)
    dsimp [offset] at eq
    omega
  let F (j : ℕ) := (2:ℝ)^j/j.factorial
  have hs : HasSum F (Real.exp 2) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (2:ℝ)
  have hc : 0≤cost r := by unfold cost; positivity
  calc
    _ ≤ ∑ i∈range T, cost r*F (offset i) := by
      apply sum_le_sum
      intro i hi
      convert! cost_shift r (offset i) using 1
      exact congrArg cost (Nat.sub_add_cancel (above i (mem_range.mp hi))).symm
    _ = cost r * ∑ j∈(range T).image offset,F j := by rw [sum_image ho,mul_sum]
    _ ≤ _ := by
      unfold horizonCost
      apply mul_le_mul_of_nonneg_left _ hc
      rw [←hs.tsum_eq]
      exact hs.summable.sum_le_tsum _ (fun _ _ ↦ by dsimp [F]; positivity)

theorem horizon_cost_zero : Tendsto horizonCost atTop (𝓝 0) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (2:ℝ)).summable.tendsto_atTop_zero
  have g := (NormedSpace.expSeries_div_hasSum_exp (1:ℝ)).summable.tendsto_atTop_zero
  change Tendsto (fun n ↦ cost n * Real.exp 2) _ _
  simpa only [cost,add_div,one_pow,zero_add,zero_mul] using (h.add g).mul_const (Real.exp 2)

#print axioms cost_shift
#print axioms schedule_cost
#print axioms horizon_cost_zero
end Erdos478.JointPoisson
