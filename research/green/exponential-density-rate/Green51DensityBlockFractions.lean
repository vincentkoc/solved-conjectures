import Green51ExponentialDensityLimit

/-! # Integer block lengths for convex combinations of density rates -/

open scoped Pointwise

open Filter Topology
namespace Green51ExponentialDensityRate

noncomputable def right_block (a : ℝ) (n : ℕ) := ⌊a*n⌋₊
noncomputable def left_block (a : ℝ) (n : ℕ) := n-right_block a n

theorem block_partition {a : ℝ} (zero : 0≤a) (one : a≤1) (n : ℕ) : left_block a n+right_block a n=n := by
  have le : (right_block a n:ℝ)≤n :=
    (Nat.floor_le (mul_nonneg zero (Nat.cast_nonneg n))).trans (by simpa using mul_le_mul_of_nonneg_right one (Nat.cast_nonneg n))
  exact Nat.sub_add_cancel (by exact_mod_cast le)

theorem right_ratio {a : ℝ} (zero : 0≤a) : Tendsto (fun n : ℕ => (right_block a n:ℝ)/n) atTop (𝓝 a) := by
  have inv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have bands : ∀ᶠ n : ℕ in atTop,a-1/n≤(right_block a n:ℝ)/n ∧ (right_block a n:ℝ)/n≤a := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have np : (0:ℝ)<n := by exact_mod_cast hn
    have lo := Nat.lt_floor_add_one (a*n)
    have hi := Nat.floor_le (mul_nonneg zero np.le)
    constructor
    · apply (le_div_iff₀ np).mpr
      rw [sub_mul,div_mul_cancel₀ _ np.ne'];unfold right_block;linarith
    · exact (div_le_iff₀ np).mpr hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds (bands.mono fun n h => h.1) (bands.mono fun n h => h.2)
  simpa using (tendsto_const_nhds (x:=a)).sub inv

theorem left_ratio {a : ℝ} (zero : 0≤a) (one : a≤1) : Tendsto (fun n : ℕ => (left_block a n:ℝ)/n) atTop (𝓝 (1-a)) := by
  apply ((tendsto_const_nhds (x:=(1:ℝ))).sub (right_ratio zero)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have eqn : (left_block a n:ℝ)+right_block a n=n := by exact_mod_cast block_partition zero one n
  change 1-(right_block a n:ℝ)/n=(left_block a n:ℝ)/n
  field_simp;linarith

theorem right_grows {a : ℝ} (pos : 0<a) : Tendsto (right_block a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop pos)

theorem left_grows {a : ℝ} (zero : 0≤a) (one : a<1) : Tendsto (left_block a) atTop atTop := by
  have lim : Tendsto (fun n : ℕ => (1-a)*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr one)
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [lim.eventually_ge_atTop (k:ℝ)] with n h
  have eqn : (left_block a n:ℝ)+right_block a n=n := by exact_mod_cast block_partition zero one.le n
  have hi : (right_block a n:ℝ)≤a*n := Nat.floor_le (mul_nonneg zero (Nat.cast_nonneg n))
  exact_mod_cast (show (k:ℝ)≤left_block a n by linarith only [h,eqn,hi])

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.right_block
#print axioms Green51ExponentialDensityRate.left_block
#print axioms Green51ExponentialDensityRate.block_partition
#print axioms Green51ExponentialDensityRate.right_ratio
#print axioms Green51ExponentialDensityRate.left_ratio
#print axioms Green51ExponentialDensityRate.right_grows
#print axioms Green51ExponentialDensityRate.left_grows
