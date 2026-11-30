import Mathlib
/-! Pointwise control of any monotone function by its Gaussian averages one width to either side. -/
noncomputable section
open MeasureTheory Real
open scoped Real
namespace GaussCircleProblem.GaussianBracket

def weight (δ u : ℝ) := δ⁻¹*Real.exp (-π*u^2/δ^2)

def average (δ : ℝ) (F : ℝ → ℝ) (R : ℝ) := ∫ u, weight δ u*F (R+u)

theorem shift_weight {δ : ℝ} (hd : 0<δ) (u : ℝ) :
    weight δ (u-δ)=Real.exp (-π)*weight δ u*Real.exp (2*π*u/δ) := by
  unfold weight
  have e : -π*(u-δ)^2/δ^2= -π + (-π*u^2/δ^2) + 2*π*u/δ := by field_simp;ring
  rw [e,Real.exp_add,Real.exp_add]
  ring

theorem signed_weight {δ : ℝ} (hd : 0<δ) (F : ℝ → ℝ) (mono : Monotone F) (R u : ℝ) :
    0 ≤ (weight δ (u-δ)-Real.exp (-π)*weight δ u)*(F (R+u)-F R) := by
  rw [shift_weight hd]
  have pos : 0≤Real.exp (-π)*weight δ u := by unfold weight;positivity
  rcases le_total 0 u with h|h
  · apply mul_nonneg
    · exact sub_nonneg.mpr (le_mul_of_one_le_right pos (Real.one_le_exp (by positivity)))
    · exact sub_nonneg.mpr (mono (by linarith))
  · apply mul_nonneg_of_nonpos_of_nonpos
    · apply sub_nonpos.mpr
      apply mul_le_of_le_one_right pos
      exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hd.le)
    · exact sub_nonpos.mpr (mono (by linarith))

theorem shift_average {δ : ℝ} (F : ℝ → ℝ) (R a : ℝ) :
    ∫ u, weight δ (u-a)*F (R+u) = average δ F (R+a) := by
  let g := fun u : ℝ => weight δ u*F ((R+a)+u)
  calc
    _ = ∫ u, g (u-a) := by congr 1;funext u;dsimp [g];ring_nf
    _ = ∫ u, g u := integral_sub_right_eq_self g a
    _ = _ := rfl

#print axioms GaussCircleProblem.GaussianBracket.shift_weight
#print axioms GaussCircleProblem.GaussianBracket.signed_weight
#print axioms GaussCircleProblem.GaussianBracket.shift_average
end GaussCircleProblem.GaussianBracket
