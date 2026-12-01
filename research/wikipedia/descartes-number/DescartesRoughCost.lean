import DescartesSpoofPopulation
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A finite separation of the smooth contribution and the cost of large prime divisors. -/

set_option pp.fullNames true

open Finset Real
namespace DescartesNumber.SpoofDensity

theorem rough_cost {e X Y : ℕ} (he : e=1 ∨ e=2) (hy : 0<Y) (hxy : Y≤X) (hx : 1≤log (X:ℝ)) :
    ((rootPopulation e X).card:ℝ) ≤ (Nat.smoothNumbersUpTo X (Y+1)).card+
      X/(Y:ℝ)*(27*(log X)^2) := by
  let U := X/Y
  have up : 0<U := Nat.div_pos hxy hy
  have rp : 0<(U:ℝ) := by exact_mod_cast up
  have uX : (U:ℝ)≤X := by exact_mod_cast Nat.div_le_self X Y
  have nn := log_nonneg (by exact_mod_cast up : (1:ℝ)≤U)
  have l := log_le_log rp uX
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have l2 : 1/2≤log (2:ℝ) := by linarith only [log_two_gt_d9]
  have u2 : log (2:ℝ)≤1 := by linarith only [log_two_lt_d9]
  have lin : 4*log (U:ℝ)/log 2 ≤ 8*log (X:ℝ) := by
    apply (div_le_iff₀ lp).mpr
    nlinarith only [l,mul_le_mul_of_nonneg_left l2 (by linarith only [hx] : 0≤8*log (X:ℝ))]
  have du : log (2*(U:ℝ))=log 2+log U := log_mul (by norm_num) rp.ne'
  have sq : (1+log (2*(U:ℝ)))^2 ≤ (3*log (X:ℝ))^2 := by
    apply pow_le_pow_left₀ _ _ 2
    · rw [du];linarith
    · rw [du];linarith
  have total : 1+4*log (U:ℝ)/log 2+2*(1+log (2*(U:ℝ)))^2 ≤ 27*(log X)^2 := by
    nlinarith only [sq,lin,hx,mul_nonneg (sub_nonneg.mpr hx) (by linarith only [hx] : 0≤log (X:ℝ))]
  have raw := finite_root_count he hy hxy
  have udiv : (U:ℝ) ≤ (X:ℝ)/Y := Nat.cast_div_le
  have xdiv : 0≤(X:ℝ)/Y := by positivity
  have term1 := mul_le_mul_of_nonneg_right udiv (by positivity : 0≤4*log (U:ℝ)/log 2)
  have term2 := mul_le_mul_of_nonneg_right udiv (sq_nonneg (1+log (2*(U:ℝ))))
  change ((rootPopulation e X).card:ℝ) ≤ (Nat.smoothNumbersUpTo X (Y+1)).card+
    (X:ℝ)/Y+(U:ℝ)*(4*log (U:ℝ)/log 2)+(2*(U:ℝ))*(1+log (2*(U:ℝ)))^2 at raw
  nlinarith only [raw,term1,term2,mul_le_mul_of_nonneg_left total xdiv]

#print axioms DescartesNumber.SpoofDensity.rough_cost
end DescartesNumber.SpoofDensity
