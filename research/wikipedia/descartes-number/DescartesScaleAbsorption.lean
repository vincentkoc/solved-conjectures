import GrimmGrowingRepresentations

/-! Absorbing the polynomial loss at a stretched exponential scale. -/

set_option pp.fullNames true

open Real Filter
open Grimm.SmoothIntervals (scale scale_atTop)
namespace DescartesNumber.SpoofDensity

theorem absorb_log_cost {δ : ℝ} (hp : 0<δ) :
    ∀ᶠ x : ℝ in atTop, 109*x^2 ≤ exp (δ*scale x) := by
  have growth := ((tendsto_exp_mul_div_rpow_atTop 4 δ hp).comp scale_atTop).eventually_ge_atTop 109
  filter_upwards [growth,eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_ge_atTop 1]
    with x big hx lx
  let H := scale x
  have xp : 0<x := by linarith
  have ln : 0<log x := by linarith
  have pos : 0<H := sqrt_pos_of_pos (mul_pos xp ln)
  have sq : H^2=x*log x := Real.sq_sqrt (mul_nonneg xp.le ln.le)
  have H2 : x ≤ H^2 := by rw [sq];nlinarith only [mul_le_mul_of_nonneg_left lx xp.le]
  change 109 ≤ exp (δ*H)/H^(4:ℝ) at big
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] at big
  have le := (le_div_iff₀ (pow_pos pos 4)).mp big
  have small := pow_le_pow_left₀ xp.le H2 2
  nlinarith only [small,le]

theorem prime_cutoff {a : ℝ} (ha : 0<a) (h1 : a<1) :
    ∀ᶠ X : ℕ in atTop,
      let K := exp (a*scale (log X))
      let Y := ⌊K/2⌋₊
      0<Y ∧ Y≤X ∧ ((Y+1:ℕ):ℝ)≤K ∧ K≤4*(Y:ℝ) := by
  have lg : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have HH := scale_atTop.comp lg
  have G := (tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos ha).mpr HH)).eventually_ge_atTop 4
  filter_upwards [G,lg.eventually_ge_atTop 1,eventually_ge_atTop 1] with X g lx hx
  let x := log (X:ℝ)
  let H := scale x
  let K := exp (a*H)
  let Y := ⌊K/2⌋₊
  change 4≤K at g
  have xp : 0<x := by dsimp [x]; linarith
  have hs : H^2=x*log x := Real.sq_sqrt (mul_nonneg xp.le (log_nonneg lx))
  have le : H≤x := by nlinarith only [hs,mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le,sq_nonneg (H-x),xp,show 0≤H from sqrt_nonneg _]
  have large : K≤X := by
    calc
      K ≤ exp x := exp_le_exp.mpr ((mul_le_of_le_one_left (sqrt_nonneg _) h1.le).trans le)
      _ = _ := exp_log (by exact_mod_cast hx : 0<(X:ℝ))
  have yn := Nat.floor_le (show 0≤K/2 by linarith)
  have yn' := Nat.lt_floor_add_one (K/2)
  change (Y:ℝ)≤K/2 at yn
  change K/2<(Y:ℝ)+1 at yn'
  have yp : 0<(Y:ℝ) := by linarith
  refine ⟨by exact_mod_cast yp,by exact_mod_cast (show (Y:ℝ)≤X by linarith),?_,?_⟩
  · change ((Y+1:ℕ):ℝ)≤K
    push_cast
    linarith
  · change K≤4*(Y:ℝ)
    linarith

#print axioms DescartesNumber.SpoofDensity.absorb_log_cost
#print axioms DescartesNumber.SpoofDensity.prime_cutoff
end DescartesNumber.SpoofDensity
