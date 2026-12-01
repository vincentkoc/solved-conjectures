import DescartesOriginalRoots
import DescartesOptimizedDensity
import DescartesSquareRootScale

/-! A stretched-exponential saving below the square-root scale for the original numbers. -/

set_option pp.fullNames true

open Finset Filter Real
open Grimm.SmoothIntervals (scale)
namespace DescartesNumber.SpoofDensity

theorem original_count {c : ℝ} (hc : c<1/2) :
    ∀ᶠ X : ℕ in atTop, ((originalNumbers X).card:ℝ) ≤ sqrt X*exp (-c*scale (log X)) := by
  let a := sqrt ((max c 0+1/2)/2)
  have m : max c 0<1/2 := max_lt hc (by norm_num)
  have ap : 0<a := sqrt_pos_of_pos (by linarith only [le_max_right c 0])
  have a2 : a^2=(max c 0+1/2)/2 := Real.sq_sqrt (by linarith only [le_max_right c 0])
  have ac : c<a^2 := by linarith only [a2,m,le_max_left c 0]
  have small : a^2<1/2 := by linarith only [a2,m]
  have hp : a<sqrt (1/2) := Real.lt_sqrt_of_sq_lt small
  filter_upwards [sqrt_cutoff_atTop.eventually (root_count hp),natural_root_scale ap small] with X roots h
  have r : ((originalNumbers X).card:ℝ) ≤ (rootPopulation 2 X.sqrt).card := by
    exact_mod_cast original_count_le_roots X
  have size : (X.sqrt:ℝ) ≤ sqrt X := Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' X)
  have diff : -a*scale (log X.sqrt) ≤ -c*scale (log X) := by
    have pos : 0 ≤ scale (log X) := sqrt_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_left h ap.le,mul_le_mul_of_nonneg_right ac.le pos]
  exact r.trans ((roots 2 (Or.inr rfl)).trans (mul_le_mul size (exp_le_exp.mpr diff)
    (exp_pos _).le (sqrt_nonneg _)))

theorem canonical_iff :
    (type_of% DescartesNumber.descartes_number_unique) ↔
      ∀ X, originalNumbers X ⊆ {descartesExample} := by
  classical
  constructor
  · intro H X n hn
    exact mem_singleton.mpr (H n (mem_filter.mp hn).2)
  · intro cover n hn
    have pos := (isDescartesNumber_odd_and_gt_one hn).2
    exact mem_singleton.mp (cover n (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,le_rfl⟩,hn⟩))

#print axioms DescartesNumber.SpoofDensity.original_count
#print axioms DescartesNumber.SpoofDensity.canonical_iff
end DescartesNumber.SpoofDensity
