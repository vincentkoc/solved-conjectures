import FormalConjectures.Arxiv.«math.0110202».BanachMazurRotation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Second moments of a random continuous linear functional on a transitive sphere. -/

open MeasureTheory Metric MulAction

namespace Arxiv.«math.0110202».DualMoments

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def moment (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ) (x : E) : ℝ :=
  ∫ w, (Y w x)^2 ∂μ

theorem moment_smul (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ) (t : ℝ) (x : E) :
    moment μ Y (t • x) = t^2*moment μ Y x := by
  simp [moment, mul_pow, integral_const_mul]

theorem radial [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]
    (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    {u : E} (hu : ‖u‖=1) (x : E) : moment μ Y x = moment μ Y u * ‖x‖^2 := by
  by_cases h : x=0
  · subst x; simp [moment]
  have hn : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm h
  obtain ⟨T,e⟩ := isPretransitive_sphere_iff.mp inferInstance u _ hu hn
  have m := inv T u
  rw [e,moment_smul] at m
  have nz := norm_ne_zero_iff.mpr h
  field_simp at m
  linarith only [m]

theorem quadratic_law (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ) (x y : E) :
    moment μ Y (x+y)+moment μ Y (x-y)=2*(moment μ Y x+moment μ Y y) := by
  unfold moment
  rw [← integral_add (fi _) (fi _), ← integral_add (fi _) (fi _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [map_add,map_sub]
  ring

theorem hilbert_of_second_moment [IsPretransitive (E ≃ₗᵢ[ℝ] E) (sphere (0:E) 1)]
    (μ : Measure Ω) (Y : Ω → E →L[ℝ] ℝ)
    (inv : ∀ (T : E ≃ₗᵢ[ℝ] E) (x : E), moment μ Y (T x) = moment μ Y x)
    (fi : ∀ x, Integrable (fun w => (Y w x)^2) μ)
    {u : E} (hu : ‖u‖=1) (detect : 0 < moment μ Y u) : InnerProductSpaceable E := by
  constructor
  intro x y
  have q := quadratic_law μ Y fi x y
  rw [radial μ Y inv hu (x+y), radial μ Y inv hu (x-y), radial μ Y inv hu x, radial μ Y inv hu y] at q
  apply mul_left_cancel₀ detect.ne' (b := _)
  nlinarith only [q]

#print axioms Arxiv.«math.0110202».DualMoments.radial
#print axioms Arxiv.«math.0110202».DualMoments.hilbert_of_second_moment

end Arxiv.«math.0110202».DualMoments
