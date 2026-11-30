import Green51CoordinateCoverAmplitude
import Green51IndependentRareHitLimits
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Floor.Semiring

/-! # The critical window for adaptive exact tilings by coordinate kernels -/

open scoped Pointwise

open Finset Filter Topology Real
namespace Green51ExactTilingMenus
open scoped Classical Pointwise

theorem critical_window {X : ℕ → Type*} [∀ r,AddGroup (X r)] [∀ r,DecidableEq (X r)] [∀ r,Fintype (X r)]
    (b L : ℕ → ℕ) {c : ℝ} (sz : ∀ r,Fintype.card (X r)=b r) (gb : Tendsto b atTop atTop)
    (large : ∀ᶠ r in atTop,3≤L r) (rate : Tendsto (fun r => (L r:ℝ)*hit_rate (b r)) atTop (𝓝 c)) :
    Tendsto (fun r => success_fraction (coordinate_menu (X r) (L r)) (b r)) atTop (𝓝 (1-exp (-c))) := by
  have hit := (tendsto_const_nhds (x:=(1:ℝ))).sub (bounded_trials (fun r => hit_rate (b r)) L (hit_vanishes.comp gb) rate)
  have draw := cube_draw_limit b L gb large
  have ratio := hit.div draw (by norm_num)
  rw [div_one] at ratio
  apply ratio.congr'
  filter_upwards [gb.eventually_gt_atTop 0,large,draw.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with r bp lp dp
  change (1-(1-hit_rate (b r))^(L r))/distinct_draw ((b r)^(L r)) (b r)=_
  apply (div_eq_iff (ne_of_gt dp)).mpr
  simpa only [mul_comm (success_fraction _ _) _] using (coordinate_fraction (X r) (sz r) bp (by omega : 0<L r)).symm

theorem above_window {X : ℕ → Type*} [∀ r,AddGroup (X r)] [∀ r,DecidableEq (X r)] [∀ r,Fintype (X r)]
    (b L : ℕ → ℕ) (sz : ∀ r,Fintype.card (X r)=b r) (gb : Tendsto b atTop atTop)
    (large : ∀ᶠ r in atTop,3≤L r) (rate : Tendsto (fun r => (L r:ℝ)*hit_rate (b r)) atTop atTop) :
    Tendsto (fun r => success_fraction (coordinate_menu (X r) (L r)) (b r)) atTop (𝓝 1) := by
  have hit := (tendsto_const_nhds (x:=(1:ℝ))).sub (abundant_trials (fun r => hit_rate (b r)) L (hit_vanishes.comp gb) rate)
  have draw := cube_draw_limit b L gb large
  have ratio := hit.div draw (by norm_num)
  rw [sub_zero,div_one] at ratio
  apply ratio.congr'
  filter_upwards [gb.eventually_gt_atTop 0,large,draw.eventually_const_lt (show (0:ℝ)<1 by norm_num)] with r bp lp dp
  change (1-(1-hit_rate (b r))^(L r))/distinct_draw ((b r)^(L r)) (b r)=_
  apply (div_eq_iff (ne_of_gt dp)).mpr
  simpa only [mul_comm (success_fraction _ _) _] using (coordinate_fraction (X r) (sz r) bp (by omega : 0<L r)).symm

noncomputable def calibrated_menu (c : ℝ) (b : ℕ) : ℕ := ⌊c/hit_rate b⌋₊+3

theorem calibration_limit {c : ℝ} (cp : 0≤c) :
    Tendsto (fun b => (calibrated_menu c b:ℝ)*hit_rate b) atTop (𝓝 c) := by
  have cap := (tendsto_const_nhds (x:=c)).add (hit_vanishes.const_mul 3)
  rw [mul_zero,add_zero] at cap
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds cap
  all_goals
    filter_upwards [eventually_gt_atTop (0:ℕ)] with b bp
    have pos := hit_positive bp
    have lo := Nat.lt_floor_add_one (c/hit_rate b)
    have hi := Nat.floor_le (div_nonneg cp pos.le)
    have l := (div_lt_iff₀ pos).mp lo
    have u := (le_div_iff₀ pos).mp hi
    unfold calibrated_menu
    push_cast
    linarith

theorem calibrated_success {c : ℝ} (cp : 0≤c) :
    Tendsto (fun n : ℕ => success_fraction (coordinate_menu (ZMod (n+1)) (calibrated_menu c (n+1))) (n+1))
      atTop (𝓝 (1-exp (-c))) := by
  have gb : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  exact critical_window _ _ (fun n => ZMod.card _) gb
    (Eventually.of_forall (fun n => by unfold calibrated_menu;omega)) ((calibration_limit cp).comp gb)

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.critical_window
#print axioms Green51ExactTilingMenus.above_window
#print axioms Green51ExactTilingMenus.calibrated_menu
#print axioms Green51ExactTilingMenus.calibration_limit
#print axioms Green51ExactTilingMenus.calibrated_success
