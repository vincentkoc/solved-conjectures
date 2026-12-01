import Green51OptimalInsuranceRate

/-! # Unit-rate protection in the expected number of surviving labels -/

open scoped Pointwise

open Filter Green51FixedErasureRedundancy
open scoped Topology

namespace Green51ShearLibraryInsurance

theorem load_rates {μ : ℕ → ℝ} {s d : ℕ → ℕ} (up : Tendsto μ atTop atTop)
    (load : Tendsto (fun i => (s i:ℝ)/μ i) atTop (𝓝 1))
    (sub : Tendsto (fun i => (d i:ℝ)/μ i) atTop (𝓝 0)) :
    Tendsto (fun i => (width (s i) (d i):ℝ)/μ i) atTop (𝓝 1) := by
  have gs : Tendsto s atTop atTop := tendsto_natCast_atTop_iff (R:=ℝ) |>.mp (by
    apply (up.atTop_mul_pos (by norm_num : (0:ℝ)<1) load).congr'
    filter_upwards [up.eventually_gt_atTop 0] with i hi
    change μ i*((s i:ℝ)/μ i) = (s i:ℝ)
    field_simp)
  have frac : Tendsto (fun i => (d i:ℝ)/s i) atTop (𝓝 0) := by
    have h := sub.div load (by norm_num)
    rw [zero_div] at h
    apply h.congr'
    filter_upwards [up.eventually_gt_atTop 0,gs.eventually_gt_atTop 0] with i hi hs
    have hn : (s i:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    change ((d i:ℝ)/μ i)/((s i:ℝ)/μ i) = (d i:ℝ)/s i
    field_simp [hi.ne',hn]
  have rate := (width_rate_iff s d gs).mpr frac
  have h := rate.mul load
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [gs.eventually_gt_atTop 0] with i hi
  have pos : (s i:ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  change ((width (s i) (d i):ℝ)/s i)*((s i:ℝ)/μ i) = (width (s i) (d i):ℝ)/μ i
  field_simp

end Green51ShearLibraryInsurance

#print axioms Green51ShearLibraryInsurance.load_rates
