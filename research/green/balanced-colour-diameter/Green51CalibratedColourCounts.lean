import Green51CriticalColourProfile

/-! # The real and integer colour counts for a prescribed critical parameter -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

noncomputable def real_colours (x t : ℝ) : ℝ := sqrt (x/load_profile x t)

noncomputable def colour_count (x t : ℝ) : ℕ := max 1 ⌊real_colours x t⌋₊

theorem profile_grows (t : ℝ) : Tendsto (fun x => load_profile x t) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ Real.tendsto_log_atTop
  filter_upwards [(profile_ratio t).eventually_const_lt (by norm_num : (1:ℝ)<3),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hr hx
  exact (by simpa only [one_mul] using (lt_div_iff₀ hx).mp hr : log x<load_profile x t).le

theorem real_colours_grow (t : ℝ) : Tendsto (fun x => real_colours x t) atTop atTop := by
  have z := (profile_ratio t).mul (isLittleO_pow_log_id_atTop (n:=1)).tendsto_div_nhds_zero
  rw [mul_zero] at z
  have zero : Tendsto (fun x => load_profile x t/x) atTop (𝓝 0) := by
    apply z.congr'
    filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
    dsimp
    field_simp [hx.ne']
  have pos : ∀ᶠ x : ℝ in atTop,0<load_profile x t/x := by
    filter_upwards [(profile_grows t).eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x hb hx
    exact div_pos hb hx
  have top := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨zero,pos⟩)
  apply Real.tendsto_sqrt_atTop.comp
  simpa only [Function.comp_def,inv_div] using top

theorem profile_over_colours (t : ℝ) : Tendsto (fun x => load_profile x t/real_colours x t) atTop (𝓝 0) := by
  have h := (profile_cube t).sqrt
  rw [sqrt_zero] at h
  apply h.congr'
  filter_upwards [(profile_grows t).eventually_gt_atTop 0,eventually_gt_atTop (0:ℝ)] with x hb hx
  have hy : 0<real_colours x t := sqrt_pos.mpr (div_pos hx hb)
  have sq : (real_colours x t)^2=x/load_profile x t := sq_sqrt (div_nonneg hx.le hb.le)
  apply (sqrt_eq_iff_eq_sq (div_nonneg (pow_nonneg hb.le _) hx.le) (div_nonneg hb.le hy.le)).mpr
  rw [div_pow,sq]
  field_simp <;> ring

theorem floor_colour_ratio (t : ℝ) :
    Tendsto (fun x => (colour_count x t:ℝ)/real_colours x t) atTop (𝓝 1) := by
  have top := real_colours_grow t
  have z := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop top
  have low := (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ))).sub z
  rw [sub_zero] at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
  · filter_upwards [top.eventually_gt_atTop 2] with x hx
    have fl := Nat.lt_floor_add_one (real_colours x t)
    have le : (⌊real_colours x t⌋₊:ℝ) ≤ colour_count x t := by exact_mod_cast le_max_right 1 _
    have hp : 0<real_colours x t := by linarith
    apply (le_div_iff₀ hp).mpr
    rw [sub_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    linarith
  · filter_upwards [top.eventually_gt_atTop 2] with x hx
    have hp : 0<real_colours x t := by linarith
    apply (div_le_one hp).mpr
    simp only [colour_count,Nat.cast_max,Nat.cast_one]
    exact max_le (by linarith) (Nat.floor_le hp.le)

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.real_colours
#print axioms Green51BalancedOmissions.colour_count
#print axioms Green51BalancedOmissions.profile_grows
#print axioms Green51BalancedOmissions.real_colours_grow
#print axioms Green51BalancedOmissions.profile_over_colours
#print axioms Green51BalancedOmissions.floor_colour_ratio
