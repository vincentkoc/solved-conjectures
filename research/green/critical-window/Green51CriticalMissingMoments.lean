import Green51BernoulliDirectionMoments
import Green51CriticalFactorialScale
import Green51CriticalProbabilityParameters
import Green51TwoTermHyperplaneCount

/-! # All factorial moments of the original missing directions in the critical window -/

open scoped Pointwise

namespace Green51PoissonRows
open Green51HyperplaneAsymptotic Filter Real
open scoped Topology

abbrev volume (n : ℕ) := Fintype.card (Half n)

theorem volume_grows : Tendsto volume atTop atTop := by
  have s : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  apply tendsto_atTop_mono (f:=scale) _ s
  intro n
  change scale n ≤ Fintype.card (Half n)
  rw [half_size]
  omega

theorem critical_factorial (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n)
    {t : ℝ} (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t))
    (j : ℕ) : Tendsto (fun n => moment (Half n) j (p n)) atTop (𝓝 ((Real.exp (-t))^j/j.factorial)) := by
  obtain ⟨mean,tiny,zero⟩ := critical_parameters _ p (tendsto_natCast_atTop_atTop.comp volume_grows) positive center
  by_cases jz : j=0
  · simp [jz,moment_zero,tendsto_const_nhds]
  have err : Tendsto (fun n => (logBudget j:ℝ)*(volume n:ℝ)*(p n)^3) atTop (𝓝 0) := by
    simpa [mul_assoc] using tiny.const_mul (logBudget j:ℝ)
  have small₀ : Tendsto (fun n => (slopeBudget j:ℝ)*(p n)^2) atTop (𝓝 0) := by
    simpa using (zero.pow 2).const_mul (slopeBudget j:ℝ)
  have bounds := positive.and ((zero.eventually_lt_const (by norm_num : (0:ℝ)<1)).and
    (small₀.eventually_lt_const (by norm_num : (0:ℝ)<1/2)))
  have negErr : Tendsto (fun n => -((logBudget j:ℝ)*(volume n:ℝ)*(p n)^3)) atTop (𝓝 0) := by simpa using err.neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tilted_limit volume volume_grows j p _ mean negErr)
    (tilted_limit volume volume_grows j p _ mean err)
  · filter_upwards [bounds] with n hp
    simpa only [Pi.neg_apply,←sub_eq_add_neg] using
      (factorial_bound (V:=Half n) j (by omega) hp.1 hp.2.1 hp.2.2.le).1
  · filter_upwards [bounds] with n hp
    exact (factorial_bound (V:=Half n) j (by omega) hp.1 hp.2.1 hp.2.2.le).2

end Green51PoissonRows

#print axioms Green51PoissonRows.volume
#print axioms Green51PoissonRows.volume_grows
#print axioms Green51PoissonRows.critical_factorial
