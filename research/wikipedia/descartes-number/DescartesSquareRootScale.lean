import DescartesScaleAbsorption

/-! Scaling the logarithmic exponent at the integer square root of the cutoff. -/

set_option pp.fullNames true

open Real Filter
open Grimm.SmoothIntervals (scale)
namespace DescartesNumber.SpoofDensity

theorem sqrt_cutoff_atTop : Tendsto Nat.sqrt atTop atTop :=
  tendsto_atTop.mpr fun n => (eventually_ge_atTop (n^2)).mono fun _ h => Nat.le_sqrt'.mpr h

theorem natural_root_scale {r : ℝ} (rp : 0<r) (rs : r^2<1/2) :
    ∀ᶠ X : ℕ in atTop, r*scale (log X) ≤ scale (log X.sqrt) := by
  let β := (r^2+1/2)/2
  let γ := r^2/β
  have bp : 0<β := by dsimp [β]; positivity
  have bs : β<1/2 := by dsimp [β];linarith only [rs]
  have gp : 0<γ := div_pos (sq_pos_of_pos rp) bp
  have gs : γ<1 := (div_lt_one bp).mpr (by dsimp [β];linarith only [rs])
  have prod : β*γ=r^2 := by dsimp [γ];field_simp
  let lg := fun X : ℕ => log (X:ℝ)
  have ltop : Tendsto lg atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have top1 := ((tendsto_const_mul_atTop_of_pos (by linarith only [bs] : 0<1-2*β)).mpr ltop).eventually_ge_atTop (log 4)
  have top2 := ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr gs)).mpr (tendsto_log_atTop.comp ltop)).eventually_ge_atTop (-log β)
  filter_upwards [top1,top2,ltop.eventually_ge_atTop 1,eventually_ge_atTop 1]
    with X large1 large2 x1 X1
  let x := lg X
  let z := log (X.sqrt:ℝ)
  change log 4 ≤ (1-2*β)*x at large1
  change -log β ≤ (1-γ)*log x at large2
  have xp : 0<x := by change 1≤x at x1;linarith
  have mp : 0<(X.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr X1
  have mo : 1≤(X.sqrt:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr X1
  have xn : 0<(X:ℝ) := by exact_mod_cast X1
  have small : (X:ℝ)<((X.sqrt:ℝ)+1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' X
  have lr := log_le_log xn (show (X:ℝ)≤4*(X.sqrt:ℝ)^2 by nlinarith only [small,mo,mul_nonneg (sub_nonneg.mpr mo) (by linarith only [mo] : 0≤3*(X.sqrt:ℝ)+1)])
  rw [log_mul (by norm_num) (pow_pos mp 2).ne',log_pow] at lr
  change x ≤ log 4 + 2*z at lr
  have zl : β*x ≤ z := by linarith only [lr,large1]
  have zp : 0<z := (mul_pos bp xp).trans_le zl
  have logle := log_le_log (mul_pos bp xp) zl
  rw [log_mul bp.ne' xp.ne'] at logle
  have ll : γ*log x ≤ log z := by linarith only [large2,logle]
  have lx : 0≤log x := log_nonneg x1
  have cmp := mul_le_mul zl ll (mul_nonneg gp.le lx) zp.le
  change r*sqrt (x*log x) ≤ sqrt (z*log z)
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,Real.sq_sqrt (mul_nonneg xp.le lx),←prod]
  linarith only [cmp]

#print axioms DescartesNumber.SpoofDensity.sqrt_cutoff_atTop
#print axioms DescartesNumber.SpoofDensity.natural_root_scale
end DescartesNumber.SpoofDensity
