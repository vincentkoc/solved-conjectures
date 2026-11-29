import Green51CriticalPoissonLaw
import Green51BernoulliHyperplaneExceptions

/-! # Critical-window probability for actual binary hyperplane nonsumsets -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology

theorem critical_empty (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => (1-p n)^(volume n)) atTop (𝓝 0) := by
  have vol := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp volume_grows
  have rise := center.add_atTop (Real.tendsto_log_atTop.comp vol)
  have scaled : Tendsto (fun n => (volume n:ℝ)*p n^2/2) atTop atTop := by simpa using rise
  have small := (critical_parameters _ p vol positive center).2.2.eventually_lt_const (by norm_num : (0:ℝ)<1)
  have product : Tendsto (fun n => (volume n:ℝ)*p n) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ scaled
    filter_upwards [positive,small] with n hp hn
    have s : p n^2/2 ≤ p n := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hn.le)]
    simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left s (Nat.cast_nonneg (volume n))
  have limit := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp product)
  apply squeeze_zero' _ _ limit
  · filter_upwards [small] with n hn using pow_nonneg (sub_nonneg.mpr hn.le) _
  · filter_upwards [small] with n hp
    have lin : 1-p n≤Real.exp (-(p n)) := by linarith [Real.add_one_le_exp (-(p n))]
    have h := pow_le_pow_left₀ (sub_nonneg.mpr hp.le) lin (volume n)
    simpa [←Real.exp_nat_mul,mul_neg] using h

theorem hyperplane_critical_window (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => exceptionProbability (Half n) (p n))
      atTop (𝓝 (1-Real.exp (-Real.exp (-t)))) := by
  have zero := critical_point_mass p positive center 0
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_mul] at zero
  have empty := critical_empty p positive center
  have lim := ((tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub zero).sub empty
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [volume_grows.eventually_gt_atTop 1] with n hn
  have h := exception_balance (V:=Half n) hn (p n)
  dsimp [volume]
  linarith

end Green51PoissonRows

#print axioms Green51PoissonRows.critical_empty
#print axioms Green51PoissonRows.hyperplane_critical_window
