import Green51PlaneThresholdLimits

/-! # A sharp global threshold in terms of the expected number of holes -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw Filter Real
open scoped Classical Topology

theorem relative_threshold (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {ε : ℝ} (he : 0<ε) :
    ((∀ᶠ n : ℕ in atTop,hole_mean n (p n)≤(1-ε)*((n:ℝ)+2)) →
      Tendsto (fun n : ℕ => chance n (p n)) atTop (𝓝 1)) ∧
    ((∀ᶠ n : ℕ in atTop,(1+ε)*((n:ℝ)+2)≤hole_mean n (p n)) →
      Tendsto (fun n : ℕ => chance n (p n)) atTop (𝓝 0)) := by
  let c := min (ε/4) (1/8)
  have cp : 0<c := lt_min (by positivity) (by norm_num)
  have c₁ : c≤ε/4 := min_le_left ..
  have c₂ : c≤1/8 := min_le_right ..
  let g (n : ℕ) := c*((n:ℝ)+2)
  have growD : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have grow : Tendsto g atTop atTop := growD.const_mul_atTop cp
  have room : ∀ᶠ n : ℕ in atTop, 0<g n ∧ 4*g n≤(n:ℝ)+2 := by
    apply Eventually.of_forall
    intro n
    dsimp [g]
    have pos : 0<(n:ℝ)+2 := by positivity
    exact ⟨mul_pos cp pos,by nlinarith [mul_le_mul_of_nonneg_right c₂ pos.le]⟩
  have wide : Tendsto (fun n : ℕ => ((n:ℝ)+2)/(g n)^2) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp growD).const_mul ((c^2)⁻¹)
    rw [mul_zero] at h
    apply h.congr' (Eventually.of_forall fun n : ℕ => ?_)
    dsimp [g,Function.comp_def]
    have pos : 0<(n:ℝ)+2 := by positivity
    field_simp
  constructor
  · intro near
    apply below_threshold p g valid room wide
    filter_upwards [near] with n hh
    have nn : 0≤(n:ℝ)+2 := by positivity
    dsimp [g]; nlinarith [mul_le_mul_of_nonneg_right c₁ nn,mul_nonneg he.le nn]
  · intro far
    apply above_threshold p g valid grow room wide
    filter_upwards [far] with n hh
    have nn : 0≤(n:ℝ)+2 := by positivity
    dsimp [g]; nlinarith [mul_le_mul_of_nonneg_right c₁ nn,mul_nonneg he.le nn]

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.relative_threshold
