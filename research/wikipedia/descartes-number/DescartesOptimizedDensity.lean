import DescartesScaleAbsorption
import DescartesOptimizedSmooth
import DescartesRoughCost

/-! Quantitative upper bounds for both spoof-factor equations at every sufficiently large cutoff. -/

set_option pp.fullNames true

open Real Filter Finset
open Grimm.SmoothIntervals (scale)
namespace DescartesNumber.SpoofDensity

theorem root_count {c : ℝ} (hc : c<sqrt (1/2)) :
    ∀ᶠ X : ℕ in atTop, ∀ e : ℕ, e=1 ∨ e=2 →
      ((rootPopulation e X).card:ℝ) ≤ X*exp (-c*scale (log X)) := by
  let s := sqrt (1/2)
  have sp : 0<s := sqrt_pos_of_pos (by norm_num)
  have s2 : s^2=1/2 := Real.sq_sqrt (by norm_num)
  have m : max c 0 < s := max_lt hc sp
  let a := (max c 0+s)/2
  have ap : 0<a := by dsimp [a];linarith only [sp,le_max_right c 0]
  have ac : c<a := by dsimp [a];linarith only [m,le_max_left c 0]
  have small : a<s := by dsimp [a];linarith only [m]
  have a1 : a<1 := by nlinarith only [small,s2,sp,sq_nonneg (s-1)]
  have a2 : a^2<1/2 := by rw [←s2];exact pow_lt_pow_left₀ small ap.le (by decide)
  let b := (1/2-a^2)/(2*a)
  have bp : 0<b := div_pos (sub_pos.mpr a2) (by positivity)
  have ab : a*(a+b)<1/2 := by dsimp [b];field_simp;nlinarith only [a2]
  have lg : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [prime_cutoff ap a1,optimized_smooth ap bp ab,lg.eventually (absorb_log_cost (sub_pos.mpr ac)),
    lg.eventually_ge_atTop 1] with X cut smooth absorb size e he
  let x := log (X:ℝ)
  let H := scale x
  let K := exp (a*H)
  let Y := ⌊K/2⌋₊
  obtain ⟨yp,yx,ys,yk⟩ := cut
  change 0<Y at yp
  change Y≤X at yx
  change K≤4*(Y:ℝ) at yk
  have xp : 0≤(X:ℝ) := Nat.cast_nonneg _
  have rp : 0<(Y:ℝ) := by exact_mod_cast yp
  have hn : 0≤H := sqrt_nonneg _
  have kp : 0<K := exp_pos _
  have sm := smooth (Y+1) (by omega) ys
  have sm1 : ((Nat.smoothNumbersUpTo X (Y+1)).card:ℝ) ≤ (X:ℝ)*exp (-a*H) := sm.trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith only [mul_nonneg bp.le hn] : -(a+b)*H≤ -a*H)) xp)
  have reciprocal : (X:ℝ)/Y ≤ 4*X*exp (-a*H) := by
    rw [neg_mul,exp_neg]
    change (X:ℝ)/Y≤4*X*K⁻¹
    rw [←div_eq_mul_inv,div_le_div_iff₀ rp kp]
    nlinarith only [mul_le_mul_of_nonneg_left yk xp]
  have rough := rough_cost he yp yx size
  change ((rootPopulation e X).card:ℝ) ≤ (Nat.smoothNumbersUpTo X (Y+1)).card+
    (X:ℝ)/Y*(27*x^2) at rough
  have x1 : 1≤x := size
  have eq : exp ((a-c)*H)*exp (-a*H)=exp (-c*H) := by rw [←exp_add];congr 1;ring
  change 109*x^2 ≤ exp ((a-c)*H) at absorb
  calc
    _ ≤ X*exp (-a*H)* (109*x^2) := by
      have non := mul_nonneg xp (exp_pos (-a*H)).le
      nlinarith only [rough,sm1,mul_le_mul_of_nonneg_right reciprocal (by positivity : 0≤27*x^2),
        mul_le_mul_of_nonneg_left (one_le_pow₀ x1 (n:=2)) non]
    _ ≤ X*exp (-a*H)*exp ((a-c)*H) := mul_le_mul_of_nonneg_left absorb (by positivity)
    _ = _ := by rw [mul_assoc,mul_comm (exp (-a*H)),eq]

#print axioms DescartesNumber.SpoofDensity.root_count
end DescartesNumber.SpoofDensity
