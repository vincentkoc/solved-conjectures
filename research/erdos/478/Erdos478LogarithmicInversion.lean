import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Inversion of a logarithmic prime ceiling with its additive constant preserved. -/
namespace Erdos478.ReflectedOrbit
open Filter Real
noncomputable section

theorem log_affine_sublinear (a b δ : ℝ) (ha : 0≤a) (hδ : 0<δ) :
    ∀ᶠ x : ℝ in atTop, a*log x+b≤δ*x := by
  let η := δ/(2*(a+1))
  have pos : 0<η := div_pos hδ (by linarith)
  filter_upwards [Real.isLittleO_log_id_atTop.bound pos,
    eventually_ge_atTop (max 0 (2*b/δ))] with x h hx
  have xp := (le_max_left ..).trans hx
  have logb : log x≤η*x := (le_abs_self _).trans (by simpa [Real.norm_eq_abs,abs_of_nonneg xp] using h)
  have c : b≤δ*x/2 := by
    have t := (div_le_iff₀ hδ).mp ((le_max_right ..).trans hx)
    linarith
  have e : a*η≤δ/2 := by
    dsimp only [η]
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<2*(a+1))).2
    linarith
  nlinarith only [mul_le_mul_of_nonneg_left logb ha,mul_le_mul_of_nonneg_right e xp,c]

private theorem invert_add_log (c ε : ℝ) (hε : 0<ε) :
    ∀ᶠ u : ℝ in atTop, ∀ s : ℝ, 0<s → s+log s≤u+c → s≤u-log u+c+ε := by
  let η := exp (-ε)
  have pos : 0<η := exp_pos _
  have small : η<1 := exp_lt_one_iff.mpr (by linarith)
  filter_upwards [log_affine_sublinear 1 (-c) (1-η) (by norm_num) (by linarith),eventually_gt_atTop (0:ℝ)] with u hu up
  intro s sp bound
  by_contra! bigger
  have scaled : η*u<s := by linarith
  have hlog := log_le_log (mul_pos pos up) scaled.le
  rw [log_mul pos.ne' up.ne',show log η= -ε from log_exp _] at hlog
  linarith

theorem invert_mass_log (c ε : ℝ) (hε : 0<ε) :
    ∃ B : ℝ,∀ x T : ℝ, 0<x → 0<T → B≤log T → 2*T≤x*(log x+c) →
      2*T≤x*(log T-log (log T)+c+log 2+ε) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp (invert_add_log (c+log 2) ε hε)
  refine ⟨B,?_⟩
  intro x T xp tp large bound
  let s := 2*T/x
  have sp : 0<s := by dsimp [s]; positivity
  have le : s≤log x+c := (div_le_iff₀ xp).mpr (by linarith)
  have eq : log s=log 2+log T-log x := by
    dsimp [s]
    rw [log_div (by positivity) xp.ne',log_mul (by norm_num) tp.ne']
  have inv := hB (log T) large s sp (by linarith only [le,eq])
  have res := (div_le_iff₀ xp).mp inv
  linarith

#print axioms log_affine_sublinear
#print axioms invert_mass_log
end
end Erdos478.ReflectedOrbit