import HyperperfectTiltedEulerProduct

/-! # Exponential form of the smooth-number contribution -/

open Finset Real
namespace HyperperfectNumber.Population

theorem smooth_population_bound {X Y : ℕ} (xpos : 0 < X) (hy : 2 ≤ Y) {d L : ℝ}
    (hd : 0 ≤ d) (half : d ≤ 1/2) (limit : d*log Y ≤ L) :
    ((Nat.smoothNumbersUpTo X Y).card:ℝ) ≤ (X:ℝ) *
      exp (-d*log X + 4*exp 1*log (1+log Y) + 8*exp L*L) := by
  have xp : 0 < (X:ℝ) := by exact_mod_cast xpos
  have rank := Grimm.SmoothIntervals.rankin X Y (s:=1-d) (by linarith)
  apply (rank.trans (mul_le_mul_of_nonneg_left (tilted_log_product hy hd half limit)
    (rpow_nonneg xp.le _))).trans_eq
  rw [rpow_def_of_pos xp,←exp_add,←exp_log xp,←exp_add]
  congr 1
  rw [log_exp]
  ring

end HyperperfectNumber.Population

#print axioms HyperperfectNumber.Population.smooth_population_bound
