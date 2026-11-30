import Green51CoordinateEntropyRates
import Green51ExactTilingTransition

/-! # Calibrating finite and abundant occupancy menus -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical Topology
variable {d : ℕ} (w : Fin (d+1) → ℕ)

noncomputable def budget (t : ℝ) (n : ℕ) := ⌊t/one_coordinate w n⌋₊+3

theorem fixed_budget (wp : 0<total_mass w) {c : ℝ} (cc : 0≤c) :
    Tendsto (fun n => (budget w c n:ℝ)*one_coordinate w n) atTop (𝓝 c) := by
  have hi := (tendsto_const_nhds (x:=c)).add ((one_vanishes w wp).const_mul 3)
  rw [mul_zero,add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
    have pos := one_positive w np wp
    have lo := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one (c/one_coordinate w n))
    have up := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg cc pos.le))
    unfold budget
    push_cast
    linarith

theorem growing_budget (wp : 0<total_mass w) :
    Tendsto (fun n : ℕ => (budget w n n:ℝ)*one_coordinate w n) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have pos := one_positive w np wp
  have lo := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one ((n:ℝ)/one_coordinate w n))
  unfold budget;push_cast;linarith

theorem budget_entropy (wp : 0<total_mass w) :
    Tendsto (fun n : ℕ => log (1+(budget w n n:ℝ))/((n*total_mass w:ℕ):ℝ)) atTop (𝓝 (shape_cost w)) := by
  have lim := (log_rate w wp).neg
  rw [neg_neg] at lim
  have grow := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (sample_growth w wp)
  have cap := (tendsto_const_nhds (x:=log 5)).div_atTop grow
  have lw : Tendsto (fun n : ℕ => log (n:ℝ)/((n*total_mass w:ℕ):ℝ)) atTop (𝓝 0) := by
    have l : Tendsto (fun n : ℕ => log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
      isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Nat.cast_mul,←div_div,zero_div] using l.div_const (total_mass w:ℝ)
  have top := (cap.add lw).add lim
  rw [add_zero,zero_add] at top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim top
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ),(one_vanishes w wp).eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n np tiny
    have pos := one_positive w np wp
    have nr : (1:ℝ)≤n := by exact_mod_cast np
    have den : (0:ℝ)<(n*total_mass w:ℕ) := by positivity
    have lo := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one ((n:ℝ)/one_coordinate w n))
    have up := (le_div_iff₀ pos).mp (Nat.floor_le (div_nonneg (show 0≤(n:ℝ) by positivity) pos.le))
    have lower : 1≤(1+(budget w n n:ℝ))*one_coordinate w n := by unfold budget;push_cast;linarith only [lo,nr,pos]
    have upper : (1+(budget w n n:ℝ))*one_coordinate w n≤5*n := by unfold budget;push_cast;linarith only [up,nr,tiny]
    have base : 0<1+(budget w n n:ℝ) := by positivity
    have ll := Real.log_nonneg lower
    have hh := Real.log_le_log (mul_pos base pos) upper
    rw [Real.log_mul base.ne' pos.ne'] at ll hh
    rw [Real.log_mul (by norm_num) (by positivity)] at hh
  · change -(log (one_coordinate w n)/_)≤_
    rw [←neg_div];exact div_le_div_of_nonneg_right (by linarith only [ll]) den.le
  · change _≤log 5/((n*total_mass w:ℕ):ℝ)+log (n:ℝ)/((n*total_mass w:ℕ):ℝ)+ -(log (one_coordinate w n)/((n*total_mass w:ℕ):ℝ))
    rw [←neg_div,←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) den.le

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.budget
#print axioms Green51TypedCoordinateMenus.fixed_budget
#print axioms Green51TypedCoordinateMenus.growing_budget
#print axioms Green51TypedCoordinateMenus.budget_entropy
