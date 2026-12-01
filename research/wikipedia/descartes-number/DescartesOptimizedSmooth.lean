import GrimmRankinScale

/-! Smooth-number counts at the square-root logarithmic scale, using Rankin's bound. -/

set_option pp.fullNames true

open Real Filter Finset
open Grimm.SmoothIntervals
namespace DescartesNumber.SpoofDensity

theorem optimized_smooth {c b : ℝ} (hc : 0<c) (hb : 0<b) (hcb : c*(c+b)<1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 2≤k → (k:ℝ)≤exp (c*scale (log X)) →
      ((Nat.smoothNumbersUpTo X k).card:ℝ) ≤ X*exp (-(c+b)*scale (log X)) := by
  let a := (c*(c+b)+1/2)/2
  have ac : c*(c+b)<a := by dsimp [a];linarith
  have ah : a<1/2 := by dsimp [a];linarith
  have c1 : c<1 := by
    by_contra! no
    nlinarith [mul_nonneg (sub_nonneg.mpr no) (add_nonneg hc.le hb.le),mul_pos hc hb]
  have lg : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lg.eventually (optimized_parameters hc c1 hb ac ah),eventually_ge_atTop 1]
    with X hX one k hk size
  let H := scale (log X)
  let d := a*log (log X)/(c*H)
  obtain ⟨dp,dh,_,all⟩ := hX
  have xp : 0<(X:ℝ) := by exact_mod_cast one
  have kp : 0<(k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have kn := log_nonneg (by exact_mod_cast (by omega : 1≤k) : (1:ℝ)≤k)
  have lk : log k ≤ c*H := (log_le_iff_le_exp kp).mpr size
  have bound := all (c*H) (kn.trans lk) le_rfl
  have monoE : exp (1+d*log k) ≤ exp (1+d*(c*H)) :=
    exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left lk dp])
  have monoL := log_le_log (by linarith only [kn] : 0<1+log k) (by linarith only [lk] : 1+log k≤1+c*H)
  have mono := mul_le_mul monoE monoL (log_nonneg (by linarith only [kn])) (exp_pos _).le
  have finalE : -d*log X+4*exp (1+d*log k)*log (1+log k) ≤ -(c+b)*H := by
    change c*H-d*log X+4*exp (1+d*(c*H))*log (1+c*H) ≤ -b*H at bound
    linarith only [bound,mono]
  have raw := (rankin X k (by linarith only [dh] : 0<1-d)).trans
    (mul_le_mul_of_nonneg_left (tilted_product hk dp dh) (rpow_nonneg xp.le _))
  calc
    _ ≤ _ := raw
    _ = exp (log X+(-d*log X+4*exp (1+d*log k)*log (1+log k))) := by
      rw [rpow_def_of_pos xp,←exp_add]
      congr 1
      ring
    _ = X*exp (-d*log X+4*exp (1+d*log k)*log (1+log k)) := by rw [exp_add,exp_log xp]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr finalE) xp.le

#print axioms DescartesNumber.SpoofDensity.optimized_smooth
end DescartesNumber.SpoofDensity
