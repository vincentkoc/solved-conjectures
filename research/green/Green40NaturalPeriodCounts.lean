import Green40HarmonicDensityDistribution

/-! # Comparing ordinary counts and logarithmic mass over a complete redundancy period -/

open Filter Finset Topology Asymptotics Green40 Green40ResidueLengthLimits Green40LogarithmicScale
  Green40DensityCutIntervals Green40HarmonicDensityDistribution
open scoped Classical

namespace Green40NaturalPeriodCounts

noncomputable def count (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if P n then 1 else 0

noncomputable def weight (P : ℕ → Prop) (N : ℕ) : ℝ :=
  ∑ n ∈ range N, if P n then logWeight n else 0

theorem count_as_card (P : ℕ → Prop) (N : ℕ) :
    count P N = ((range N).filter P).card := by
  unfold count
  rw [←Finset.sum_filter]; simp

theorem count_mono (P : ℕ → Prop) : Monotone (count P) := by
  intro a b h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro n _ _
  split_ifs <;> norm_num

theorem window_comparison (P : ℕ → Prop) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (count P b-count P a)/b ≤ weight P b-weight P a ∧
    weight P b-weight P a ≤ (count P b-count P a)/a := by
  unfold count weight
  rw [←Finset.sum_Ico_eq_sub _ hab,←Finset.sum_Ico_eq_sub _ hab,Finset.sum_div,Finset.sum_div]
  constructor <;> apply Finset.sum_le_sum <;> intro n hn
  · have h := mem_Ico.mp hn
    have s := weight_sandwich (n:=n) (by omega)
    split_ifs
    · refine le_trans ?_ s.1
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_of_lt h.2
    · simp
  · have h := mem_Ico.mp hn
    have s := weight_sandwich (n:=n) (by omega)
    split_ifs
    · refine le_trans s.2 ?_
      exact one_div_le_one_div_of_le (by exact_mod_cast ha) (by exact_mod_cast h.1)
    · simp

theorem start_scale {R : ℕ} (hr : 0 < R) :
    Tendsto (fun k : ℕ => (start R k : ℝ)/2^k) atTop (𝓝 (coefficient R 0)) := by
  simpa only [start,Nat.zero_add] using normalized_tendsto hr 0

theorem next_scale {R : ℕ} (hr : 0 < R) :
    Tendsto (fun k : ℕ => (start R (k+1) : ℝ)/2^k) atTop (𝓝 (coefficient R 0*2)) := by
  apply (((start_scale hr).comp (tendsto_add_atTop_nat 1)).mul_const 2).congr
  intro k
  change ((start R (k+1) : ℝ)/2^(k+1))*2 = _
  rw [pow_succ]
  field_simp

private theorem accumulate {a : ℕ → ℝ}
    (h : Tendsto (fun k : ℕ => (a (k+1)-a k)/2^k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => a k/2^k) atTop (𝓝 0) := by
  let g := fun k : ℕ => (2:ℝ)^k
  have geom (K : ℕ) : (∑ k ∈ range K, g k) = 2^K-1 := by
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih,pow_succ];dsimp [g];ring
  have powup := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have up : Tendsto (fun k => ∑ i ∈ range k, g i) atTop atTop := by
    simp_rw [geom]
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [powup.eventually_ge_atTop (b+1)] with k hk using by linarith
  have small := (isLittleO_of_tendsto (g:=g) (fun k hk => ((pow_ne_zero k (by norm_num : (2:ℝ) ≠ 0)) hk).elim) h).sum_range
    (fun _ => by dsimp [g]; positivity) up
  have lim := small.tendsto_div_nhds_zero
  simp only [geom,Finset.sum_range_sub] at lim
  have invlim := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop powup
  have conv := (lim.mul (invlim.const_sub 1)).add ((tendsto_const_nhds (x:=a 0)).div_atTop powup)
  rw [zero_mul,zero_add] at conv
  apply conv.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  have nz : (2:ℝ)^k-1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ (by norm_num) (by omega)).ne'
  change ((a k-a 0)/(2^k-1))*(1-1/2^k)+a 0/2^k = _
  field_simp
  ring

theorem zero_count_of_window {R : ℕ} (hr : 0 < R) (P : ℕ → Prop)
    (small : Tendsto (fun k => weight P (start R (k+1))-weight P (start R k)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => count P N/N) atTop (𝓝 0) := by
  let a := fun k => count P (start R k)
  have ord (k : ℕ) : start R k ≤ start R (k+1) :=
    Green40HarmonicSupportingValues.shortest_mono hr (Nat.mul_le_mul_left R (Nat.le_succ k))
  have dlim : Tendsto (fun k : ℕ => (a (k+1)-a k)/2^k) atTop (𝓝 0) := by
    have hi := small.mul (next_scale hr)
    rw [zero_mul] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · exact Eventually.of_forall fun k => div_nonneg (sub_nonneg.mpr (count_mono P (ord k))) (by positivity)
    · filter_upwards [(start_up hr).eventually_ge_atTop 1] with k hk
      have bpos : 0 < (start R (k+1) : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hk (ord k)
      have less := (div_le_iff₀ bpos).mp (window_comparison P hk (ord k)).1
      convert div_le_div_of_nonneg_right less (by positivity : (0:ℝ) ≤ 2^k) using 1
      ring
  have alim := accumulate dlim
  have shifted := ((alim.comp (tendsto_add_atTop_nat 1)).mul_const 2)
  rw [zero_mul] at shifted
  have ub : Tendsto (fun k => a (k+1)/(start R k : ℝ)) atTop (𝓝 0) := by
    have lim := shifted.div (start_scale hr) (coefficient_pos hr 0).ne'
    rw [zero_div] at lim
    apply lim.congr
    intro k
    change (a (k+1)/2^(k+1)*2)/((start R k : ℝ)/2^k) = _
    rw [pow_succ]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (ub.comp (block_up hr))
  · exact Eventually.of_forall fun N => div_nonneg (by rw [count_as_card]; positivity) (by positivity)
  · filter_upwards [((start_up hr).comp (block_up hr)).eventually_ge_atTop 1] with N hN
    have h := brackets hr N
    apply div_le_div₀ (by rw [count_as_card];positivity) (count_mono P h.2.le) (by exact_mod_cast hN) (by exact_mod_cast h.1)

theorem window_of_zero_count {R : ℕ} (hr : 0 < R) (P : ℕ → Prop)
    (small : Tendsto (fun N : ℕ => count P N/N) atTop (𝓝 0)) :
    Tendsto (fun k => weight P (start R (k+1))-weight P (start R k)) atTop (𝓝 0) := by
  have bt := (start_up hr).comp (tendsto_add_atTop_nat 1)
  have lo := start_scale hr
  have hi := next_scale hr
  have lim := ((small.comp bt).mul hi).div lo (coefficient_pos hr 0).ne'
  rw [zero_mul,zero_div] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [(start_up hr).eventually_ge_atTop 1] with k hk
    have ord : start R k ≤ start R (k+1) :=
      Green40HarmonicSupportingValues.shortest_mono hr (Nat.mul_le_mul_left R (Nat.le_succ k))
    exact (div_nonneg (sub_nonneg.mpr (count_mono P ord)) (by positivity)).trans (window_comparison P hk ord).1
  · filter_upwards [(start_up hr).eventually_ge_atTop 1,bt.eventually_ge_atTop 1] with k hk hk'
    have ord : start R k ≤ start R (k+1) :=
      Green40HarmonicSupportingValues.shortest_mono hr (Nat.mul_le_mul_left R (Nat.le_succ k))
    have p : 0 ≤ count P (start R k) := by rw [count_as_card]; positivity
    have upper := (window_comparison P hk ord).2.trans
      (div_le_div_of_nonneg_right (sub_le_self _ p) (by positivity))
    change _ ≤ (count P (start R (k+1))/(start R (k+1) : ℝ)*((start R (k+1) : ℝ)/2^k)) /
      ((start R k : ℝ)/2^k)
    have nz : (start R (k+1) : ℝ) ≠ 0 := by exact_mod_cast (show start R (k+1) ≠ 0 by omega)
    calc _ ≤ count P (start R (k+1))/(start R k : ℝ) := upper
         _ = _ := by field_simp

#print axioms window_of_zero_count
#print axioms count_as_card
#print axioms window_comparison
#print axioms zero_count_of_window
end Green40NaturalPeriodCounts
