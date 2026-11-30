import Mathlib

/-! # The two endpoint scales in the finite-component extremum -/

noncomputable section

namespace Green3ComponentDeficitScales

open Filter Real
open scoped Topology

def scale (n : ℕ) : ℝ := log n / n

def highTime (n : ℕ) : ℝ := (2/3)*scale n

def lowTime (n : ℕ) : ℝ := (2/3)*(log n-log (log n))/n

theorem large_log : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem scale_zero : Tendsto scale atTop (𝓝 0) :=
  isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem positive_scale : ∀ᶠ n in atTop, 0<scale n := by
  filter_upwards [eventually_gt_atTop 1] with n hn
  exact div_pos (log_pos (by exact_mod_cast hn)) (by positivity)

theorem high_ratio : Tendsto (fun n => highTime n/scale n) atTop (𝓝 (2/3)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [positive_scale] with n hn
  simp [highTime,hn.ne']

theorem low_ratio : Tendsto (fun n => lowTime n/scale n) atTop (𝓝 (2/3)) := by
  have tiny : Tendsto (fun n : ℕ => log (log n)/log n) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp large_log
  have h := (tendsto_const_nhds (x := (2/3:ℝ))).mul ((tendsto_const_nhds (x := (1:ℝ))).sub tiny)
  apply (by simpa using h : Tendsto (fun n : ℕ => (2/3:ℝ)*(1-log (log n)/log n)) atTop (𝓝 (2/3))).congr'
  filter_upwards [eventually_gt_atTop 1] with n hn
  have pos : (0:ℝ)<n := by positivity
  have lp : 0<log n := log_pos (by exact_mod_cast hn)
  dsimp [lowTime,scale]
  field_simp

theorem time_zero {u : ℕ → ℝ} (h : Tendsto (fun n => u n/scale n) atTop (𝓝 (2/3))) :
    Tendsto u atTop (𝓝 0) := by
  apply (by simpa using h.mul scale_zero : Tendsto (fun n => u n/scale n*scale n) atTop (𝓝 0)).congr'
  filter_upwards [positive_scale] with n hn
  exact div_mul_cancel₀ _ hn.ne'

theorem response {u : ℕ → ℝ} (h : Tendsto (fun n => u n/scale n) atTop (𝓝 (2/3))) :
    Tendsto (fun n => (1-exp (-u n))/scale n) atTop (𝓝 (2/3)) := by
  have pos := h.eventually_const_lt (show (0:ℝ)<2/3 by norm_num)
  have hn : ∀ᶠ n in atTop, -u n≠0 := by
    filter_upwards [pos] with n hp
    intro ne
    have eq : u n=0 := by linarith
    simp [eq] at hp
  have toZero : Tendsto (fun n => -u n) atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using (time_zero h).neg,hn⟩
  have deriv := (hasDerivAt_exp 0).tendsto_slope.comp toZero
  have hdiv : Tendsto (fun n => (1-exp (-u n))/u n) atTop (𝓝 1) := by
    convert deriv using 1 <;> simp [Function.comp_def,slope_def_field] <;> ring
  apply (by simpa using hdiv.mul h :
    Tendsto (fun n => ((1-exp (-u n))/u n)*(u n/scale n)) atTop (𝓝 (2/3))).congr'
  filter_upwards [hn] with n he
  have une : u n≠0 := by simpa using he
  field_simp

end Green3ComponentDeficitScales

#print axioms Green3ComponentDeficitScales.response
