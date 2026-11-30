import Green51MultiplicityWordRates

/-! # The polynomial prefactor for an integral occupancy profile -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Topology

theorem scaled_limit {c : ℕ} (cp : 0<c) :
    Tendsto (fun n : ℕ => scaled_hit (n*c)/sqrt n) atTop (𝓝 (sqrt (2*π*c))) := by
  have grow : Tendsto (fun n : ℕ => n*c) atTop atTop := tendsto_atTop.2 (fun k => (eventually_ge_atTop k).mono (fun n h => h.trans (Nat.le_mul_of_pos_right n cp)))
  have lim := (prefactor.comp grow).mul_const (sqrt (2*π*c))
  rw [one_mul] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have rn : 0< sqrt (n:ℝ) := by positivity
  have rc : 0< sqrt (2*π*c) := by positivity
  change scaled_hit (n*c)/sqrt (2*((n*c:ℕ):ℝ)*π)*sqrt (2*π*c)=_
  rw [Nat.cast_mul,show 2*((n:ℝ)*c)*π=n*(2*π*c) by ring,sqrt_mul (by positivity)]
  field_simp

variable {d : ℕ} (w : Fin (d+1) → ℕ)

noncomputable def normalizer := (2*π*total_mass w)/(∏ j∈occupied w,sqrt (2*π*w j))

theorem denominator_limit :
    Tendsto (fun n : ℕ => (∏ j,scaled_hit (n*w j))/(sqrt n)^(occupied w).card)
      atTop (𝓝 (∏ j∈occupied w,sqrt (2*π*w j))) := by
  have lim := tendsto_finsetProd (occupied w) (fun j hj => scaled_limit (Nat.pos_of_ne_zero (mem_filter.mp hj).2))
  apply lim.congr
  intro n
  rw [prod_div_distrib,prod_const]
  congr 1
  apply prod_subset (subset_univ _)
  intro j _ miss
  have z : w j=0 := by simpa [occupied] using miss
  simp [z,scaled_hit,hit_rate]

theorem prefactor_limit (wp : 0<total_mass w) :
    Tendsto (fun n : ℕ => one_coordinate w n*exp ((n*total_mass w:ℕ)*shape_cost w)*
      (sqrt n)^(occupied w).card/n) atTop (𝓝 (normalizer w)) := by
  have pos : 0<(∏ j∈occupied w,sqrt (2*π*w j)) := by
    apply prod_pos;intro j hj
    have h := Nat.pos_of_ne_zero (mem_filter.mp hj).2
    positivity
  have v := ((scaled_limit wp).pow 2).div (denominator_limit w) pos.ne'
  rw [sq_sqrt (by positivity)] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  have h := exact_factors w np wp
  have den : (0:ℝ)<∏ j,scaled_hit (n*w j) := by
    apply prod_pos;intro j _;exact zero_lt_one.trans_le (scaled_hit_bounds _).1
  have root : sqrt (n:ℝ)≠0 := by positivity
  change (scaled_hit (n*total_mass w)/sqrt n)^2/((∏ j,scaled_hit (n*w j))/(sqrt n)^(occupied w).card)=_
  rw [div_pow,sq_sqrt (by positivity),div_div_eq_mul_div]
  field_simp
  rw [←h]
  ring

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.scaled_limit
#print axioms Green51TypedCoordinateMenus.normalizer
#print axioms Green51TypedCoordinateMenus.denominator_limit
#print axioms Green51TypedCoordinateMenus.prefactor_limit
