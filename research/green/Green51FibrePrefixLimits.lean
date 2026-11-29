import Green51FibreSingletonStep
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # The singleton limit and a uniform error bound at a finite prefix -/

open Finset Filter
open scoped Topology
namespace Green51FibreLaws

private theorem reserve_sum (b : ℕ → Bool) (n j : ℕ) :
    ∑ i ∈ range j, weight b (i+n) ≤ budget b n-budget b (j+n) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.succ_add]
    linarith [(weight_bounds b (j+n)).2]

theorem weight_tail (b : ℕ → Bool) (n : ℕ) : ∑' i,weight b (i+n) ≤ budget b n := by
  apply Real.tsum_le_of_sum_range_le (fun i => (weight_bounds b (i+n)).1.le)
  intro j
  have nonneg : 0 ≤ budget b (j+n) := by unfold budget allowance;positivity
  linarith [reserve_sum b n j]

theorem summable_weight (b : ℕ → Bool) : Summable (weight b) := by
  apply summable_of_sum_range_le (fun i => (weight_bounds b i).1.le) (c:=budget b 0)
  intro j
  have h := reserve_sum b 0 j
  simp only [Nat.add_zero] at h
  have nonneg : 0 ≤ budget b j := by unfold budget allowance;positivity
  linarith

noncomputable def singletonLimit (b : ℕ → Bool) : ℝ := 1-∑' i,weight b i

private theorem raw_prefix (b : ℕ → Bool) (n : ℕ) :
    raw b n + ∑ i ∈ range n,weight b i=1 := by
  induction n with
  | zero => simp [raw_start]
  | succ n ih => rw [raw_step,sum_range_succ];linarith

theorem limit_error (b : ℕ → Bool) (n : ℕ) :
    0 ≤ raw b n-singletonLimit b ∧ raw b n-singletonLimit b ≤ budget b n := by
  have tail := (summable_weight b).sum_add_tsum_nat_add n
  have eq : raw b n-singletonLimit b=∑' i,weight b (i+n) := by
    unfold singletonLimit
    linarith [raw_prefix b n]
  rw [eq]
  exact ⟨tsum_nonneg (fun i => (weight_bounds b (i+n)).1.le),weight_tail b n⟩

theorem budget_vanishes (b : ℕ → Bool) : Tendsto (budget b) atTop (𝓝 0) := by
  have grow : Tendsto (fun i => (slots b i:ℝ)) atTop atTop := by
    simp only [slots,Nat.cast_pow,Nat.cast_ofNat]
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp (bits_grow b).tendsto_atTop
  exact tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show 2≠0 by decide)).comp grow)

theorem raw_limit (b : ℕ → Bool) : Tendsto (raw b) atTop (𝓝 (singletonLimit b)) := by
  have near := squeeze_zero (fun n => (limit_error b n).1) (fun n => (limit_error b n).2) (budget_vanishes b)
  simpa using near.add_const (singletonLimit b)

end Green51FibreLaws
#print axioms Green51FibreLaws.limit_error
#print axioms Green51FibreLaws.raw_limit
