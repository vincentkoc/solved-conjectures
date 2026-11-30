import Green51SparseRateBlocks
import Green51ConvexDensityRate

/-! # The dimension rate at densities near the square root of the cube size -/

open scoped Pointwise

open Filter Topology
namespace Green51ExponentialDensityRate

theorem slope_limit : Tendsto sparse_slope atTop (𝓝 (Real.log 2/2)) := by
  have g : Tendsto (fun b : ℕ => 2*(b:ℝ)+1) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2)).atTop_add (tendsto_const_nhds (x:=(1:ℝ)))
  have tail : Tendsto (fun b : ℕ => (1:ℝ)/(2*b+1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop g
  have l := ((tendsto_const_nhds (x:=(1:ℝ))).add tail).div_const 2
  convert l.mul_const (Real.log 2) using 1
  · funext b
    have den : 2*(b:ℝ)+1≠0 := by positivity
    unfold sparse_slope;field_simp;ring
  · ring

theorem sparse_rate_zero (b : ℕ) : dimension_rate (sparse_slope b)=0 := by
  obtain ⟨k,bound⟩ := sparse_block_bound b
  let d := 2*b+1
  have grow : Tendsto (fun s : ℕ => d*s) atTop atTop := tendsto_atTop.mpr (fun j => (eventually_ge_atTop j).mono
    fun s hs => hs.trans (Nat.le_mul_of_pos_left _ (by dsimp [d];omega)))
  have vanish : Tendsto (fun s : ℕ => (k:ℝ)/((d*s:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp grow)
  have upper : dimension_rate (sparse_slope b)≤0 := by
    apply le_of_tendsto_of_tendsto ((rate_limit (slope_positive b).le).comp grow) vanish
    filter_upwards [bound] with s h
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg (d*s))
  exact le_antisymm upper (rate_between (slope_positive b).le).1

theorem square_root_boundary {h : ℝ} (big : Real.log 2/2≤h) : dimension_rate h=0 := by
  have pos : 0<Real.log 2/2 := by positivity
  have convergence := (rate_continuous pos).tendsto.comp slope_limit
  have same : dimension_rate (Real.log 2/2)=0 := tendsto_nhds_unique convergence (by simpa [Function.comp_def,sparse_rate_zero] using (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
  exact le_antisymm ((rate_antitone pos.le big).trans same.le) (rate_between (pos.trans_le big).le).1

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.slope_limit
#print axioms Green51ExponentialDensityRate.sparse_rate_zero
#print axioms Green51ExponentialDensityRate.square_root_boundary
