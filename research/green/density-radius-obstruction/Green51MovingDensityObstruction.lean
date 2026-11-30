import Green51UniformFrameDensityGap
import Green51TruncatedLogarithmicBudgets
import Green51SmallDensityCodimension

/-! # A uniform codimension bound for all density thresholds -/

open scoped Pointwise

open Filter Topology
namespace Green51DensityRadiusBound
open scoped Classical

theorem moving_density_gap : ∀ᶠ n : ℕ in atTop,∀ α : ℝ,0<α → α≤density_base^2 →
    min (Real.log (1/α)/(4*(-Real.log density_base))) (Real.log n/8000)*Real.sqrt n ≤
      ((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by
  have growth := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [uniform_frame_gap,growth.eventually_ge_atTop 4000] with n obstruct big
  intro α ha hs
  change 4000≤Real.log n at big
  have cap : 2≤Real.log n/2000 := by linarith only [big]
  obtain ⟨K,pos,room,mass,lower⟩ := budget_under_cap base_pos base_lt_one ha hs cap
  have dim := obstruct K pos room α mass
  apply le_trans _ dim
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    min (Real.log (1/α)/(4*(-Real.log density_base))) (Real.log n/8000) =
      min (Real.log (1/α)/(2*(-Real.log density_base))) (Real.log n/2000/2)/2 := by
        rw [←min_div_div_right (by norm_num : (0:ℝ)≤2)]
        congr 1 <;> ring
    _ ≤ _ := by linarith only [lower]

theorem uniform_density_codimension : ∃ c α₀ : ℝ,0<c ∧ 0<α₀ ∧ α₀<1 ∧
    ∀ᶠ n : ℕ in atTop,∀ α : ℝ,0<α → α≤α₀ →
    c*min (Real.log (1/α)) (Real.log n)*Real.sqrt n≤((n-Green51.guaranteedMaxCosetDim n α:ℕ):ℝ) := by
  let a := -Real.log density_base
  have ap : 0<a := neg_pos.mpr (Real.log_neg base_pos base_lt_one)
  let c := min (1/(4*a)) (1/8000)
  have cp : 0<c := lt_min (by positivity) (by norm_num)
  have lt1 : density_base^2<1 := pow_lt_one₀ base_pos.le base_lt_one (by decide)
  refine ⟨c,density_base^2,cp,pow_pos base_pos 2,lt1,?_⟩
  filter_upwards [moving_density_gap,eventually_ge_atTop 1] with n good hn
  intro α ha hs
  have L : 0≤Real.log (1/α) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith only [hs,lt1]))
  have N : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  apply le_trans _ (good α ha hs)
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply le_min
  · calc
      c*min (Real.log (1/α)) (Real.log n) ≤ (1/(4*a))*Real.log (1/α) :=
        mul_le_mul (min_le_left ..) (min_le_left ..) (le_min L N) (by positivity)
      _ = _ := by dsimp [a]; ring
  · calc
      c*min (Real.log (1/α)) (Real.log n) ≤ (1/8000)*Real.log n :=
        mul_le_mul (min_le_right ..) (min_le_right ..) (le_min L N) (by norm_num)
      _ = _ := by ring

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.moving_density_gap
#print axioms Green51DensityRadiusBound.uniform_density_codimension
