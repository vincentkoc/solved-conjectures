import Green51CriticalCardinalityShift

/-! # Joint critical and variance limits under the two size perturbations -/

open scoped Pointwise

namespace Green51PoissonRows
open Filter Real
open scoped Topology

theorem shifted_critical (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t))
    (a : ℝ) :
    (∀ᶠ n in atTop, 0≤shifted p a n ∧ shifted p a n≤1) ∧
    Tendsto (fun n => (volume n:ℝ)*(shifted p a n)^2/2-Real.log (volume n)) atTop (𝓝 t) ∧
    Tendsto (fun n => (volume n:ℝ)*shifted p a n/(width n)^2) atTop (𝓝 0) := by
  have rates := scaled_rate_limit p positive center
  have zero := (critical_parameters _ p (tendsto_natCast_atTop_atTop.comp volume_grows) positive center).2.2
  have iw : Tendsto (fun n => (1:ℝ)/width n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop width_growth
  have cor : Tendsto (fun n => a/(width n)^2) atTop (𝓝 0) := by
    simpa [div_pow,div_eq_mul_inv] using (iw.pow 2).const_mul a
  have sz : Tendsto (shifted p a) atTop (𝓝 0) := by
    change Tendsto (fun n => p n+a/(width n)^2) atTop (𝓝 0)
    simpa using zero.add cor
  constructor
  · filter_upwards [sz.eventually_le_const (by norm_num : (0:ℝ)<1),rates.2.eventually_ge_atTop (-a)] with n one lb
    refine ⟨?_,one⟩
    have w := width_pos n
    dsimp [shifted]
    have e : -(p n)≤a/(width n)^2 := (le_div_iff₀ (sq_pos_of_pos w)).mpr (by nlinarith)
    linarith
  constructor
  · have last : Tendsto (fun n => a^2/(2*width n)) atTop (𝓝 0) := by
      have h := iw.const_mul (a^2/2)
      rw [mul_zero] at h
      exact h.congr (fun n => by field_simp [(width_pos n).ne'] <;> ring)
    have lim := (center.add (rates.1.const_mul a)).add last
    simpa only [mul_zero,add_zero] using lim.congr (fun n => by rw [(shifted_identities p a n).2.2]; ring)
  · have last := iw.const_mul a
    simpa only [mul_zero,add_zero] using (rates.1.add last).congr (fun n => by
      rw [(shifted_identities p a n).2.1]; ring)

end Green51PoissonRows

#print axioms Green51PoissonRows.shifted_critical
