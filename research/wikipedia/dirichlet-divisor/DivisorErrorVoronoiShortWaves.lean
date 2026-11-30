import FormalConjectures.Wikipedia.DirichletDivisorProblem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Short-interval cancellation of the linearized Voronoï phases for the divisor error. -/
noncomputable section
open Finset Real
namespace DirichletDivisorProblem.VoronoiSmoothing

def frequency (n : ℕ) : ℝ := 4 * π * sqrt n
def mode (n : ℕ) (t : ℝ) : ℝ := cos (frequency n * t - π / 4)
def wave (n : ℕ) (a b : ℝ) : ℝ := ∫ t in a..b, mode n t

theorem short_wave (n : ℕ) {a b : ℝ} (ab : a ≤ b) :
    |wave n a b| ≤ b-a := by
  have H := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=mode n)
    (C:=1) (fun t _ => by simpa only [Real.norm_eq_abs,mode] using abs_cos_le_one (frequency n*t-π/4))
  simpa only [wave,Real.norm_eq_abs,one_mul,abs_of_nonneg (sub_nonneg.mpr ab)] using H

theorem cancelled_wave {n : ℕ} (pn : 0 < n) (a b : ℝ) :
    |wave n a b| ≤ 1/sqrt n := by
  have root : 0 < sqrt (n:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr pn)
  have f : 0 < frequency n := by unfold frequency;positivity
  have E : wave n a b = (frequency n)⁻¹ *
      (sin (frequency n*b-π/4)-sin (frequency n*a-π/4)) := by
    unfold wave mode
    rw [show (fun t : ℝ => cos (frequency n*t-π/4)) = (fun t => cos (frequency n*t+(-(π/4)))) by rfl,
      intervalIntegral.integral_comp_mul_add _ f.ne',integral_cos]
    rfl
  rw [E,abs_mul,abs_of_pos (inv_pos.mpr f)]
  have diff (u v : ℝ) : |sin u-sin v| ≤ 2 := (abs_sub _ _).trans (by linarith [abs_sin_le_one u,abs_sin_le_one v])
  apply (mul_le_mul_of_nonneg_left (diff _ _) (inv_pos.mpr f).le).trans
  rw [←div_eq_inv_mul]
  apply (div_le_div_iff₀ f root).mpr
  unfold frequency
  nlinarith only [mul_pos (show 0 < (4:ℝ)*π-2 by linarith only [Real.pi_gt_three]) root]

theorem interpolated_wave {n : ℕ} (pn : 0 < n) {a b h : ℝ} (ab : a ≤ b) (len : b-a ≤ h) :
    |wave n a b| * (n:ℝ)^(1/4:ℝ) ≤ sqrt h := by
  have root := sqrt_pos.mpr (Nat.cast_pos.mpr pn : (0:ℝ) < n)
  have H := (short_wave n ab).trans len
  have J := cancelled_wave pn a b
  have S := mul_le_mul H J (abs_nonneg _) (le_trans (abs_nonneg _) H)
  have pow_sq : ((n:ℝ)^(1/4:ℝ))^2 = sqrt n := by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow]
    norm_num
  apply (Real.le_sqrt (mul_nonneg (abs_nonneg _) (rpow_nonneg (Nat.cast_nonneg _) _)) ((sub_nonneg.mpr ab).trans len)).mpr
  rw [mul_pow,pow_sq,sq]
  apply (le_div_iff₀ root).mp
  simpa only [one_div,div_eq_mul_inv,one_mul] using S

#print axioms DirichletDivisorProblem.VoronoiSmoothing.short_wave
#print axioms DirichletDivisorProblem.VoronoiSmoothing.cancelled_wave
#print axioms DirichletDivisorProblem.VoronoiSmoothing.interpolated_wave
end DirichletDivisorProblem.VoronoiSmoothing
