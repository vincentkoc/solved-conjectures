import Mathlib

/-! A dyadic translation sweeps a gap of length ℓ at a cost bounded by its
length times its logarithmic scale. -/

open Real Finset Filter Topology

namespace Green94DyadicGapEntropy

noncomputable def step (a : ℝ) (n : ℕ) : ℝ := a/2*(1/2:ℝ)^n

noncomputable def cost (a l : ℝ) : ℝ := ∑' n, min l (step a n)

theorem geom (a : ℝ) : HasSum (step a) a := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left (a/2)
  rw [show a/2*(1-(1/2:ℝ))⁻¹=a by ring] at h
  exact h

theorem summable_cost {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) :
    Summable (fun n => min l (step a n)) := by
  apply Summable.of_nonneg_of_le (fun n => le_min hl (by dsimp [step]; positivity)) (fun n => min_le_right _ _) (geom a).summable

theorem le_scale {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) : cost a l ≤ a := by
  calc
    cost a l ≤ ∑' n,step a n := (summable_cost ha hl).tsum_le_tsum (fun _ => min_le_right _ _) (geom a).summable
    _ = a := (geom a).tsum_eq

theorem split_at {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (k : ℕ) :
    cost a l ≤ k*l+a*(1/2:ℝ)^k := by
  let F (i : ℕ) := min l (step a i)
  have sumF : Summable F := summable_cost ha hl
  have head : ∑ i ∈ range k,F i ≤ k*l := by
    calc
      _ ≤ ∑ _i ∈ range k,l := sum_le_sum (fun _ _ => min_le_left _ _)
      _ = _ := by simp
  have tail : HasSum (fun n => step a (n+k)) (a*(1/2:ℝ)^k) := by
    simpa only [step,pow_add,mul_assoc] using (geom a).mul_right ((1/2:ℝ)^k)
  have tailF := (summable_nat_add_iff k).2 sumF
  have hh := tailF.tsum_le_tsum (fun i => min_le_right l (step a (i+k))) tail.summable
  rw [tail.tsum_eq] at hh
  change (∑' n,F n) ≤ _
  rw [← sumF.sum_add_tsum_nat_add k]
  exact add_le_add head hh

noncomputable def entropy (l : ℝ) : ℝ := (2+logb 2 l⁻¹)*l

theorem entropy_bound {a l : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hl : 0 < l) (hl' : l ≤ 1) :
    cost a l ≤ entropy l := by
  let y := logb 2 l⁻¹
  have hy : 0 ≤ y := Real.logb_nonneg (by norm_num) ((one_le_inv₀ hl).2 hl')
  let k := ⌈y⌉₊
  have low : y ≤ (k:ℝ) := Nat.le_ceil _
  have high : (k:ℝ) ≤ y+1 := (Nat.ceil_lt_add_one hy).le
  have p : l⁻¹ ≤ (2:ℝ)^k := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num) (inv_pos.mpr hl)).1 low
  have dec : (1/2:ℝ)^k ≤ l := by
    rw [one_div,inv_pow]
    exact (inv_le_comm₀ (by positivity) hl).2 p
  have scaled : a*(1/2:ℝ)^k ≤ l := (mul_le_of_le_one_left (by positivity) ha').trans dec
  have first := mul_le_mul_of_nonneg_right high hl.le
  calc
    cost a l ≤ k*l+a*(1/2:ℝ)^k := split_at ha hl.le k
    _ ≤ (2+y)*l := by linarith only [first,scaled]
    _ = entropy l := rfl

theorem nonneg {a l : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) : 0 ≤ cost a l :=
  tsum_nonneg (fun n => le_min hl (by dsimp [step]; positivity))

theorem entropy_bound_zero {a l : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    cost a l ≤ entropy l := by
  rcases hl.eq_or_lt with rfl|hp
  · have z (n : ℕ) : min 0 (step a n)=0 := min_eq_left (by dsimp [step]; positivity)
    simp [cost,z,entropy]
  · exact entropy_bound ha ha' hp hl'

theorem total_tends_zero {ι : Type*} (l : ι → ℝ) (hl : ∀ j, 0 ≤ l j)
    (hl' : ∀ j, l j ≤ 1) (hs : Summable (fun j => entropy (l j))) :
    Tendsto (fun a : ℝ => ∑' j,cost |a| (l j)) (𝓝 0) (𝓝 0) := by
  have h0 : Tendsto (fun a : ℝ => |a|) (𝓝 0) (𝓝 0) := by simpa using (continuous_abs.tendsto (0:ℝ))
  have limit (j : ι) : Tendsto (fun a : ℝ => cost |a| (l j)) (𝓝 0) (𝓝 0) :=
    squeeze_zero (fun _ => nonneg (abs_nonneg _) (hl j)) (fun _ => le_scale (abs_nonneg _) (hl j)) h0
  have dom : ∀ᶠ a : ℝ in 𝓝 0, ∀ j, ‖cost |a| (l j)‖ ≤ entropy (l j) := by
    filter_upwards [h0.eventually_lt_const zero_lt_one] with a ha j
    rw [Real.norm_eq_abs,abs_of_nonneg (nonneg (abs_nonneg _) (hl j))]
    exact entropy_bound_zero (abs_nonneg _) ha.le (hl j) (hl' j)
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hs limit dom

end Green94DyadicGapEntropy
