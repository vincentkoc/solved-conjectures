import Green51RoundingColourWindow

/-! # Calibration of the single-colour coverage window -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

noncomputable def single_load (x t : ℝ) := 2*(log x+t)
noncomputable def single_colours (x t : ℝ) := sqrt (x/single_load x t)
noncomputable def single_count (x t : ℝ) : ℕ := max 1 ⌊single_colours x t⌋₊

theorem single_load_grows (t : ℝ) : Tendsto (fun x => single_load x t) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Real.tendsto_log_atTop
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop (-2*t)] with x hx
  dsimp [single_load];linarith

theorem single_load_cube (t : ℝ) : Tendsto (fun x => (single_load x t)^3/x) atTop (𝓝 0) := by
  have z := (tendsto_const_nhds (x:=t)).div_atTop Real.tendsto_log_atTop
  have rat := ((tendsto_const_nhds (x:=(1:ℝ))).add z).const_mul 2
  have a := (rat.pow 3).mul (isLittleO_pow_log_id_atTop (n:=3)).tendsto_div_nhds_zero
  rw [mul_zero] at a
  apply a.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  dsimp [single_load];field_simp [hx.ne'] <;> ring

theorem single_growth (t : ℝ) : Tendsto (fun x => single_colours x t) atTop atTop := by
  have z : Tendsto (fun x => single_load x t/x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (single_load_cube t)
    · filter_upwards [(single_load_grows t).eventually_gt_atTop 1,eventually_gt_atTop (0:ℝ)] with x h p
      exact div_nonneg (by linarith) p.le
    · filter_upwards [(single_load_grows t).eventually_gt_atTop 1,eventually_gt_atTop (0:ℝ)] with x h p
      apply div_le_div_of_nonneg_right _ p.le
      simpa only [pow_one] using (pow_le_pow_right₀ h.le (by decide : 1 ≤ 3))
  have pp : ∀ᶠ x : ℝ in atTop,0<single_load x t/x := by
    filter_upwards [(single_load_grows t).eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x h p
    exact div_pos h p
  have top := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨z,pp⟩)
  apply Real.tendsto_sqrt_atTop.comp
  simpa only [Function.comp_def,inv_div] using top

theorem single_rounding_cost (t : ℝ) : Tendsto (fun x => single_load x t/single_colours x t) atTop (𝓝 0) := by
  have h := (single_load_cube t).sqrt
  rw [sqrt_zero] at h
  apply h.congr'
  filter_upwards [(single_load_grows t).eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x hb hx
  have hy : 0<single_colours x t := sqrt_pos.mpr (div_pos hx hb)
  have sq : (single_colours x t)^2=x/single_load x t := sq_sqrt (div_nonneg hx.le hb.le)
  apply (sqrt_eq_iff_eq_sq (div_nonneg (pow_nonneg hb.le _) hx.le) (div_nonneg hb.le hy.le)).mpr
  rw [div_pow,sq]
  field_simp <;> ring

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.single_load
#print axioms Green51BalancedOmissions.single_colours
#print axioms Green51BalancedOmissions.single_count
#print axioms Green51BalancedOmissions.single_load_grows
#print axioms Green51BalancedOmissions.single_load_cube
#print axioms Green51BalancedOmissions.single_growth
#print axioms Green51BalancedOmissions.single_rounding_cost
