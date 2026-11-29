import Green51NormalizedSliceCount
import Green51TwoTermHyperplaneCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Relative asymptotics uniformly beyond the square-root logarithmic threshold -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem rare_window (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) (bound : k≤4*q)
    {a : ℝ} (a₀ : 0<a) (a₁ : a<1) (t : ℝ)
    (deep : 16*(q:ℝ)*(Real.log (8*q)+t) ≤ a^2*(k:ℝ)^2) :
    (1-a)*(1-fraction V q k) ≤ Real.exp (-t) := by
  have oq := Fintype.card_pos (α:=V)
  have qp : 0<q := by omega
  have hr : 0<(q:ℝ) := by exact_mod_cast qp
  have expLe : Real.log (8*q)+t ≤ a^2*(k:ℝ)^2/(16*q) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [mul_comm] using deep
  calc
    _ ≤ _ := relative_error q k order pos bound a₀ a₁
    _ ≤ (8*q)*Real.exp (-(Real.log (8*q)+t)) := by gcongr
    _ = Real.exp (Real.log (8*q))*Real.exp (-(Real.log (8*q)+t)) := by
      rw [Real.exp_log (by positivity)]
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

theorem moving_window (k : ℕ → ℕ) {a : ℝ} (a₀ : 0<a) (a₁ : a<1)
    (t : ℕ → ℝ) (grow : Tendsto t atTop atTop)
    (sizes : ∀ᶠ n in atTop, 0<k n ∧ k n≤4*scale n ∧
      16*(scale n:ℝ)*(Real.log (8*scale n)+t n) ≤ a^2*(k n:ℝ)^2) :
    Tendsto (fun n => fraction (Half n) (scale n) (k n)) atTop (𝓝 1) := by
  have tail : Tendsto (fun n => Real.exp (-(t n))/(1-a)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)).div_const (1-a)
  have h := squeeze_zero' (f:=fun n => 1-fraction (Half n) (scale n) (k n))
    (g:=fun n => Real.exp (-(t n))/(1-a)) ?_ ?_ tail
  · have h' := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub h
    simpa using h'
  · filter_upwards [sizes] with n hn
    exact sub_nonneg.mpr (fraction_le_one _ _ (half_size n) hn.1 hn.2.1)
  · filter_upwards [sizes] with n hn
    apply (le_div_iff₀ (by linarith : 0<1-a)).mpr
    simpa only [mul_comm (1-a)] using rare_window _ _ (half_size n) hn.1 hn.2.1 a₀ a₁ (t n) hn.2.2

end Green51SliceThreshold

#print axioms Green51SliceThreshold.rare_window
#print axioms Green51SliceThreshold.moving_window
