import Green51ColumnStirlingLimits
import Green51FinitePoissonCost

/-! # Exponential rarity of any fixed finite occupancy profile -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Topology
variable {d : ℕ} (w : Fin (d+1) → ℕ)

theorem sample_growth (wp : 0<total_mass w) : Tendsto (fun n : ℕ => n*total_mass w) atTop atTop :=
  tendsto_atTop.2 (fun k => (eventually_ge_atTop k).mono (fun n h => h.trans (Nat.le_mul_of_pos_right n wp)))

theorem amplitude_positive (wp : 0<total_mass w) : 0<normalizer w := by
  unfold normalizer
  apply div_pos (by positivity)
  apply prod_pos;intro j hj
  have h := Nat.pos_of_ne_zero (mem_filter.mp hj).2
  positivity

theorem one_positive {n : ℕ} (np : 0<n) (wp : 0<total_mass w) : 0<one_coordinate w n := by
  have h := exact_factors w np wp
  have f : 0< scaled_hit (n*total_mass w) := zero_lt_one.trans_le (scaled_hit_bounds _).1
  have dt : 0<∏ j,scaled_hit (n*w j) := prod_pos (fun j _ => zero_lt_one.trans_le (scaled_hit_bounds _).1)
  have pos : 0<one_coordinate w n*exp ((n*total_mass w:ℕ)*shape_cost w)*(∏ j,scaled_hit (n*w j)) := h ▸ sq_pos_of_pos f
  exact pos_of_mul_pos_left (pos_of_mul_pos_left pos dt.le) (exp_pos _).le

theorem cost_positive (wp : 0<total_mass w) : 0< shape_cost w :=
  finite_cost_pos _ _ (finite_law w wp).1 (finite_law w wp).2.2

theorem log_rate (wp : 0<total_mass w) :
    Tendsto (fun n : ℕ => log (one_coordinate w n)/((n*total_mass w:ℕ):ℝ)) atTop (𝓝 (-shape_cost w)) := by
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (sample_growth w wp)
  have close := ((prefactor_limit w wp).log (amplitude_positive w wp).ne').div_atTop grow
  have lw : Tendsto (fun n : ℕ => log (n:ℝ)/((n*total_mass w:ℕ):ℝ)) atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Nat.cast_mul,←div_div,zero_div] using l.div_const (total_mass w:ℝ)
  have rate := ((close.sub ((lw.div_const 2).const_mul ((occupied w).card:ℝ))).add lw).sub (tendsto_const_nhds (x:=shape_cost w))
  simp only [zero_div,mul_zero,sub_zero,add_zero,zero_sub] at rate
  apply rate.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have f := one_positive w np wp
  have den : ((n*total_mass w:ℕ):ℝ)≠0 := by positivity
  change log (one_coordinate w n*exp ((n*total_mass w:ℕ)*shape_cost w)*(sqrt n)^(occupied w).card/n)/((n*total_mass w:ℕ):ℝ)-
    (occupied w).card*(log (n:ℝ)/((n*total_mass w:ℕ):ℝ)/2)+log (n:ℝ)/((n*total_mass w:ℕ):ℝ)-shape_cost w=_
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_mul f.ne' (exp_pos _).ne',
    log_pow,log_sqrt (by positivity),log_exp]
  field_simp
  ring

theorem one_vanishes (wp : 0<total_mass w) : Tendsto (one_coordinate w) atTop (𝓝 0) := by
  have cp := cost_positive w wp
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (sample_growth w wp)
  have lim := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (grow.const_mul_atTop (half_pos cp)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n np using (one_positive w np wp).le
  filter_upwards [(log_rate w wp).eventually_lt_const (show -shape_cost w< -(shape_cost w/2) by linarith),eventually_gt_atTop (0:ℕ)] with n hn np
  have den : (0:ℝ)<(n*total_mass w:ℕ) := by positivity
  apply (Real.log_le_iff_le_exp (one_positive w np wp)).mp
  change log (one_coordinate w n)≤ -(shape_cost w/2*((n*total_mass w:ℕ):ℝ))
  simpa only [neg_mul] using ((div_lt_iff₀ den).mp hn).le

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.sample_growth
#print axioms Green51TypedCoordinateMenus.amplitude_positive
#print axioms Green51TypedCoordinateMenus.one_positive
#print axioms Green51TypedCoordinateMenus.cost_positive
#print axioms Green51TypedCoordinateMenus.log_rate
#print axioms Green51TypedCoordinateMenus.one_vanishes
