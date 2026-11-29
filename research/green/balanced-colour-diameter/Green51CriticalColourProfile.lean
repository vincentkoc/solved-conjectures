import Green51RoundedColourLoads

/-! # The explicit second order centre of the colour window -/

open scoped Pointwise

open Filter Real
open scoped Topology
namespace Green51BalancedOmissions

noncomputable def load_profile (x t : ℝ) := 3*log x-log (log x)-log 3+2*t

theorem profile_ratio (t : ℝ) :
    Tendsto (fun x : ℝ => load_profile x t/log x) atTop (𝓝 3) := by
  have l := Real.tendsto_log_atTop
  have small := (isLittleO_pow_log_id_atTop (n:=1)).tendsto_div_nhds_zero.comp l
  have h := ((tendsto_const_nhds (f:=atTop) (x:=(3:ℝ))).sub small).add
    ((tendsto_const_nhds (x:=(2*t-log 3))).div_atTop l)
  norm_num at h
  apply h.congr'
  filter_upwards [l.eventually_gt_atTop 0] with x hx
  dsimp [load_profile]
  field_simp [hx.ne'] <;> ring

theorem profile_log (t : ℝ) :
    Tendsto (fun x : ℝ => log (load_profile x t)-log (log x)) atTop (𝓝 (log 3)) := by
  have h := (profile_ratio t).log (by norm_num : (3:ℝ)≠0)
  apply h.congr'
  filter_upwards [(profile_ratio t).eventually_const_lt (show (0:ℝ)<3 by norm_num),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hr hx
  have hb : 0<load_profile x t := (div_pos_iff_of_pos_right hx).mp hr
  exact log_div hb.ne' hx.ne'

theorem profile_cube (t : ℝ) :
    Tendsto (fun x : ℝ => (load_profile x t)^3/x) atTop (𝓝 0) := by
  have base := (isLittleO_pow_log_id_atTop (n:=3)).tendsto_div_nhds_zero
  have h := ((profile_ratio t).pow 3).mul base
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
  dsimp
  field_simp [hx.ne']

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.load_profile
#print axioms Green51BalancedOmissions.profile_ratio
#print axioms Green51BalancedOmissions.profile_log
#print axioms Green51BalancedOmissions.profile_cube
