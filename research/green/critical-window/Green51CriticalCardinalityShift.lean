import Green51CriticalMissingMoments

/-! # A cube-root perturbation preserves the critical coordinate and separates row sizes -/

open scoped Pointwise

namespace Green51PoissonRows
open Filter Real
open scoped Topology

noncomputable def width (n : ℕ) : ℝ := (volume n:ℝ)^(1/3:ℝ)
noncomputable def shifted (p : ℕ → ℝ) (a : ℝ) (n : ℕ) := p n+a/(width n)^2

theorem width_pos (n : ℕ) : 0<width n := Real.rpow_pos_of_pos (by exact_mod_cast Fintype.card_pos) _

theorem width_cube (n : ℕ) : (width n)^3=(volume n:ℝ) := by
  unfold width
  rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem width_growth : Tendsto width atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp (tendsto_natCast_atTop_atTop.comp volume_grows)

theorem scaled_rate_limit (p : ℕ → ℝ) (positive : ∀ᶠ n in atTop, 0≤p n) {t : ℝ}
    (center : Tendsto (fun n => (volume n:ℝ)*(p n)^2/2-Real.log (volume n)) atTop (𝓝 t)) :
    Tendsto (fun n => width n*p n) atTop (𝓝 0) ∧ Tendsto (fun n => (width n)^2*p n) atTop atTop := by
  have vol := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp volume_grows
  have tiny := (critical_parameters _ p vol positive center).2.1
  have tinyPow := tiny.rpow_const (Or.inr (by norm_num : (0:ℝ)≤1/3))
  rw [Real.zero_rpow (by norm_num : (1/3:ℝ)≠0)] at tinyPow
  have a : Tendsto (fun n => width n*p n) atTop (𝓝 0) := by
    apply tinyPow.congr'
    filter_upwards [positive] with n hn
    change ((volume n:ℝ)*p n^3)^(1/3:ℝ)=_
    rw [←width_cube n,←mul_pow,←Real.rpow_natCast_mul (mul_nonneg (width_pos n).le hn)]
    norm_num
  have rise := center.add_atTop (Real.tendsto_log_atTop.comp vol)
  have grow : Tendsto (fun n => (volume n:ℝ)*p n^2/2) atTop atTop := by simpa using rise
  refine ⟨a,tendsto_atTop_mono' atTop ?_ grow⟩
  filter_upwards [a.eventually_lt_const (by norm_num : (0:ℝ)<1),positive] with n small hp
  rw [←width_cube]
  have h := mul_nonneg (by positivity : 0≤(width n)^2*p n) (sub_nonneg.mpr small.le)
  nlinarith [mul_nonneg (sq_nonneg (width n)) hp]

theorem shifted_identities (p : ℕ → ℝ) (a : ℝ) (n : ℕ) :
    (volume n:ℝ)*shifted p a n=(volume n:ℝ)*p n+a*width n ∧
    (volume n:ℝ)*shifted p a n/(width n)^2=width n*p n+a/width n ∧
    (volume n:ℝ)*(shifted p a n)^2/2=(volume n:ℝ)*(p n)^2/2+a*(width n*p n)+a^2/(2*width n) := by
  dsimp [shifted]
  rw [←width_cube n]
  have pos := width_pos n
  constructor
  · field_simp <;> ring
  · constructor <;> field_simp <;> ring

end Green51PoissonRows

#print axioms Green51PoissonRows.width
#print axioms Green51PoissonRows.shifted
#print axioms Green51PoissonRows.width_pos
#print axioms Green51PoissonRows.width_cube
#print axioms Green51PoissonRows.width_growth
#print axioms Green51PoissonRows.scaled_rate_limit
#print axioms Green51PoissonRows.shifted_identities
