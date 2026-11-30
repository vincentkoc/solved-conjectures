import Green51ConditionalTypeTrials
import Green51CoordinateEntropyRates
import Green51ExactTilingTransition

/-! # The fixed-size critical window for arbitrary rational occupancy types -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes Green51ExactTilingMenus
namespace Green51TypedCoordinateMenus
open scoped Classical Pointwise Topology
variable {d : ℕ} (w : Fin (d+1) → ℕ)
variable (X : ℕ → Type*) [∀ n,Fintype (X n)] [∀ n,DecidableEq (X n)] [∀ n,AddGroup (X n)]

noncomputable def physical (L : ℕ → ℕ) (n : ℕ) :=
  fraction (coordinate_menu (X n) (L n)) (n*total_mass w) (proportions w (total_mass w))

theorem approximation (wp : 0<total_mass w) (mean : (∑ j,w j*j.val)=total_mass w) (L : ℕ → ℕ)
    (sz : ∀ᶠ n in atTop,Fintype.card (X n)=n*total_mass w) (large : ∀ᶠ n in atTop,3≤L n) :
    Tendsto (fun n => physical w X L n-(1-(1-one_coordinate w n)^(L n))) atTop (𝓝 0) := by
  let b := fun n => n*total_mass w
  have grow := sample_growth w wp
  have draw := cube_draw_limit b L grow large
  have vanish := (tendsto_const_nhds (x:=(1:ℝ))).sub draw
  rw [sub_self] at vanish
  have absBound : ∀ᶠ n in atTop,|physical w X L n-(1-(1-one_coordinate w n)^(L n))|≤1-distinct_draw ((b n)^(L n)) (b n) := by
    filter_upwards [sz,large,grow.eventually_ge_atTop d,eventually_gt_atTop (0:ℕ)] with n nth lng wide np
    have enough : d≤(b n)^(L n-1) := wide.trans (Nat.le_self_pow (by omega : L n-1≠0) (b n))
    have h := coordinate_error (X n) nth (repeated w n) (Nat.mul_pos np wp) (by omega) enough
      (multiplicities_total w n) (multiplicities_weight w n mean)
    rw [repeated_law w np wp] at h
    exact h
  have low := vanish.neg
  rw [neg_zero] at low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low vanish
    (absBound.mono (fun _ h => (abs_le.mp h).1)) (absBound.mono (fun _ h => (abs_le.mp h).2))

theorem critical (wp : 0<total_mass w) (mean : (∑ j,w j*j.val)=total_mass w) (L : ℕ → ℕ)
    (sz : ∀ᶠ n in atTop,Fintype.card (X n)=n*total_mass w) (large : ∀ᶠ n in atTop,3≤L n) {c : ℝ}
    (rate : Tendsto (fun n => (L n:ℝ)*one_coordinate w n) atTop (𝓝 c)) :
    Tendsto (physical w X L) atTop (𝓝 (1-exp (-c))) := by
  have law := (tendsto_const_nhds (x:=(1:ℝ))).sub (bounded_trials (one_coordinate w) L (one_vanishes w wp) rate)
  simpa only [sub_add_cancel,zero_add] using (approximation w X wp mean L sz large).add law

theorem abundant (wp : 0<total_mass w) (mean : (∑ j,w j*j.val)=total_mass w) (L : ℕ → ℕ)
    (sz : ∀ᶠ n in atTop,Fintype.card (X n)=n*total_mass w) (large : ∀ᶠ n in atTop,3≤L n)
    (rate : Tendsto (fun n => (L n:ℝ)*one_coordinate w n) atTop atTop) :
    Tendsto (physical w X L) atTop (𝓝 1) := by
  have law := (tendsto_const_nhds (x:=(1:ℝ))).sub (abundant_trials (one_coordinate w) L (one_vanishes w wp) rate)
  simpa only [sub_add_cancel,zero_add,sub_zero] using (approximation w X wp mean L sz large).add law

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.physical
#print axioms Green51TypedCoordinateMenus.approximation
#print axioms Green51TypedCoordinateMenus.critical
#print axioms Green51TypedCoordinateMenus.abundant
