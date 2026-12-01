import Mathlib

/-! The real Fourier density of an even function in the one-dimensional convention. -/

open MeasureTheory
open scoped FourierTransform ComplexConjugate

namespace Green42RealRadialTransform

def complexify (f : ℝ → ℝ) (x : ℝ) : ℂ := (f x:ℂ)

noncomputable def phase (w x : ℝ) : ℂ := (Real.fourierChar (x*w) : ℂ)

noncomputable def density (f : ℝ → ℝ) (w : ℝ) : ℝ := (𝓕 (complexify f) w).re

theorem phase_norm (w x : ℝ) : ‖phase w x‖=1 := Circle.norm_coe _

theorem phase_neg (w x : ℝ) : phase w (-x)=conj (phase w x) := by
  simp only [phase,neg_mul,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem phase_sub (w x y : ℝ) : phase w (x-y)=phase w x*conj (phase w y) := by
  unfold phase
  rw [sub_mul,sub_eq_add_neg,AddChar.map_add_eq_mul,Circle.coe_mul,
    AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem phase_continuous (x : ℝ) : Continuous (fun w => phase w x) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp (continuous_const.mul continuous_id))

theorem transform (f : ℝ → ℝ) (w : ℝ) :
    𝓕 (complexify f) w = ∫ x,phase w (-x)*f x := by
  simp only [Real.fourier_real_eq,Circle.smul_def,smul_eq_mul,phase,neg_mul,complexify]

theorem transform_real (f : ℝ → ℝ) (hf : f.Even) (w : ℝ) :
    (density f w:ℂ)=𝓕 (complexify f) w := by
  apply Complex.conj_eq_iff_re.mp
  rw [transform,← integral_conj]
  calc _ = ∫ x : ℝ,phase w x*f x := by
             apply integral_congr_ae
             filter_upwards with x
             simp [phase_neg,map_mul]
       _ = ∫ x : ℝ,phase w (-x)*f x := by
             simpa only [show ∀ x, f (-x)=f x from hf] using (integral_neg_eq_self (fun x : ℝ => phase w x*f x) volume).symm

theorem integrable_phase (D : ℝ → ℝ) (hi : Integrable D) (x : ℝ) :
    Integrable (fun w => phase w x*(D w:ℂ)) := by
  apply hi.norm.mono' ((phase_continuous x).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable))
  filter_upwards with w
  change ‖phase w x*(D w:ℂ)‖ ≤ ‖D w‖
  simp [phase_norm]

theorem inversion (f : ℝ → ℝ) (hf : Continuous f) (even : f.Even)
    (hI : Integrable (complexify f)) (hF : Integrable (𝓕 (complexify f))) (x : ℝ) :
    f x=∫ w,(phase w x).re*density f w := by
  have di : Integrable (density f) := hF.re
  have z := hI.fourierInv_fourier_eq hF ((Complex.continuous_ofReal.comp hf).continuousAt (x:=x))
  rw [Real.fourierInv_eq] at z
  have eq : (∫ w,phase w x*(density f w:ℂ))=(f x:ℂ) := by
    change _=complexify f x
    rw [← z]
    apply integral_congr_ae
    filter_upwards with w
    rw [transform_real f even]
    simp only [phase,Circle.smul_def,smul_eq_mul,Real.inner_apply,mul_comm]
  have re := congrArg Complex.re eq
  calc f x = (∫ w,phase w x*(density f w:ℂ)).re := re.symm
       _ = ∫ w,(phase w x*(density f w:ℂ)).re := (integral_re (integrable_phase _ di x)).symm
       _ = _ := by simp [Complex.mul_re]

end Green42RealRadialTransform
