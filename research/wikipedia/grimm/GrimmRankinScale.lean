import GrimmFiniteExceptions
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Optimizing Rankin's parameter at the scale √(log X log log X). -/
namespace Grimm.SmoothIntervals
open Real Filter

noncomputable def scale (x : ℝ) := sqrt (x*log x)

private theorem eventual_log_le_power {r C : ℝ} (hr : 0<r) (hC : 0<C) :
    ∀ᶠ x : ℝ in atTop, log x ≤ C*x^r := by
  filter_upwards [(isLittleO_log_rpow_atTop hr).bound hC,eventually_ge_atTop (1:ℝ)] with x h hx
  change ‖log x‖ ≤ C*‖x^r‖ at h
  simpa only [Real.norm_eq_abs,abs_of_nonneg (log_nonneg hx),
    abs_of_nonneg (rpow_nonneg (zero_le_one.trans hx) r)] using h

theorem optimized_parameters {c a b : ℝ} (hc : 0<c) (hc' : c<1)
    (hb : 0<b) (hab : c*(c+b)<a) (ha' : a<1/2) :
    ∀ᶠ x : ℝ in atTop,
      let H := scale x
      let d := a*log x/(c*H)
      0 ≤ d ∧ d ≤ 1/2 ∧ c*H ≤ x ∧
        ∀ y : ℝ, 0 ≤ y → y ≤ c*H →
          y-d*x+4*exp (1+d*y)*log (1+y) ≤ -b*H := by
  have ha : 0<a := lt_trans (mul_pos hc (by linarith)) hab
  let η := a/c-c-b
  have ηp : 0<η := by
    dsimp [η]
    have := (lt_div_iff₀ hc).mpr (by linarith only [hab] : (c+b)*c<a)
    linarith
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    eventual_log_le_power (r:=1/2) (by norm_num) (show 0<c/(2*a) by positivity),
    eventual_log_le_power (r:=1/2-a) (by linarith) (show 0<η/(8*exp 1) by positivity)]
    with x hx lx small cost
  let H := scale x
  let d := a*log x/(c*H)
  have xp : 0<x := by linarith
  have lp : 0<log x := by linarith
  have hp : 0<H := sqrt_pos_of_pos (mul_pos xp lp)
  have sq : H^2 = x*log x := Real.sq_sqrt (mul_nonneg xp.le lp.le)
  have low : sqrt x ≤ H := Real.sqrt_le_sqrt (le_mul_of_one_le_right xp.le lx)
  have high : H ≤ x := by nlinarith [mul_le_mul_of_nonneg_left (log_le_self xp.le) xp.le]
  have cH : c*H ≤ x := (mul_le_of_le_one_left hp.le hc'.le).trans high
  have dp : 0≤d := by dsimp [d]; positivity
  have dh : d ≤ 1/2 := by
    apply (div_le_iff₀ (mul_pos hc hp)).mpr
    rw [←Real.sqrt_eq_rpow] at small
    have u := (le_div_iff₀ (by positivity : 0<2*a)).mp (show log x ≤ (c*sqrt x)/(2*a) by simpa only [div_mul_eq_mul_div] using small)
    nlinarith only [u,mul_le_mul_of_nonneg_left low hc.le]
  have eq₁ : d*(c*H) = a*log x := div_mul_cancel₀ _ (mul_ne_zero hc.ne' hp.ne')
  have eq₂ : d*x = (a/c)*H := by
    dsimp [d]
    field_simp
    nlinarith only [sq]
  refine ⟨dp,dh,cH,?_⟩
  intro y hy hy'
  change y-d*x+4*exp (1+d*y)*log (1+y) ≤ -b*H
  have e : exp (1+d*y) ≤ exp 1*x^a := by
    rw [Real.rpow_def_of_pos xp,←exp_add]
    apply exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_left hy' dp,eq₁]
  have l : log (1+y) ≤ 2*log x := by
    have := Real.log_le_log (by linarith : 0<1+y) (show 1+y≤x^2 by
      nlinarith [hy'.trans cH,mul_nonneg (show 0≤x-2 by linarith) xp.le])
    simpa only [Real.log_pow,Nat.cast_ofNat] using this
  have eprod := mul_le_mul e l (log_nonneg (by linarith)) (by positivity)
  have pows : x^a*x^(1/2-a) = sqrt x := by
    rw [←Real.rpow_add xp,show a+(1/2-a)=1/2 by ring,Real.sqrt_eq_rpow]
  have ecost : 8*exp 1*(x^a*log x) ≤ η*sqrt x := by
    rw [←pows]
    have mul := mul_le_mul_of_nonneg_left cost (show 0≤x^a by positivity)
    have hh := mul_le_mul_of_nonneg_left mul (show 0≤8*exp 1 by positivity)
    apply hh.trans_eq
    field_simp
  have total : 4*exp (1+d*y)*log (1+y) ≤ η*H := by
    nlinarith only [eprod,ecost,mul_le_mul_of_nonneg_left low ηp.le]
  rw [eq₂]
  dsimp [η] at total
  linarith

#print axioms Grimm.SmoothIntervals.optimized_parameters
end Grimm.SmoothIntervals
