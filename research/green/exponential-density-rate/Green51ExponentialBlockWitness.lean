import Green51RateMonotonicity

/-! # Transferring an inverse-dimension block into the exponential rate -/

open scoped Pointwise

open Filter Topology Green51DensityRadiusBound
namespace Green51ExponentialDensityRate

theorem exp_threshold {h : ℝ} {m : ℕ} (mp : 0< m) (large : Real.log m≤h*m) : weight h m≤1/(m:ℝ) := by
  have pos : (0:ℝ)< m := by exact_mod_cast mp
  calc
    weight h m ≤ Real.exp (-Real.log m) := Real.exp_le_exp.mpr (by linarith only [large])
    _ = _ := by rw [Real.exp_neg,Real.exp_log pos,one_div]

theorem block_rate_gap : ∃ c : ℝ,0<c ∧ ∀ᶠ m : ℕ in atTop,∀ h : ℝ,0≤h → Real.log m≤h*m →
    c*Real.log m*Real.sqrt m≤(1-dimension_rate h)*m := by
  obtain ⟨c,q,cp,qp,ql,unif⟩ := uniform_density_codimension
  have inv : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨c,cp,?_⟩
  filter_upwards [unif,(tendsto_order.mp inv).2 q qp,eventually_gt_atTop 0] with m good small mp
  intro h pos size
  have realp : (0:ℝ)< m := by exact_mod_cast mp
  have invle : 1/(m:ℝ)≤1 := small.le.trans ql.le
  have orig := good (1/m) (by positivity) small.le
  have mo := monotone_density (n:=m) (exp_threshold mp size) invle
  have cap := (le_div_iff₀ realp).mp (rate_le_block pos (Nat.ne_of_gt mp))
  have mo' : (Green51.guaranteedMaxCosetDim m (weight h m):ℝ) ≤ Green51.guaranteedMaxCosetDim m (1/(m:ℝ)) := by exact_mod_cast mo
  have lim : Green51.guaranteedMaxCosetDim m (1/(m:ℝ))≤ m := dimension_bound m invle
  have orig' : c*Real.log m*Real.sqrt m≤ (m:ℝ)-Green51.guaranteedMaxCosetDim m (1/(m:ℝ)) := by
    rw [←Nat.cast_sub lim]
    simpa only [one_div,inv_inv,min_self] using orig
  linarith only [cap,mo',orig']

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.exp_threshold
#print axioms Green51ExponentialDensityRate.block_rate_gap
