import DivisorErrorVoronoiSamples
import DivisorErrorSmoothingScale
import DivisorErrorMonotoneVariation
/-! Bounds for the sampled main term and the one-sided propagation cost at the balancing width. -/
noncomputable section
open Real
namespace DirichletDivisorProblem.VoronoiSmoothing

theorem window_log {b t : ℝ} (bp : 1 ≤ b) (bt : b ≤ 2*t) :
    (1+log (⌊b⌋₊:ℝ))^2+1 ≤ logWeight t := by
  have h : (1:ℕ) ≤ ⌊b⌋₊ := Nat.le_floor (by simpa using bp)
  have cast : (1:ℝ) ≤ (⌊b⌋₊:ℝ) := by exact_mod_cast h
  have logle := Real.log_le_log (by linarith : (0:ℝ) < (⌊b⌋₊:ℝ)) ((Nat.floor_le (by linarith : 0 ≤ b)).trans bt)
  unfold logWeight
  have P : 0 ≤ 1 + log (⌊b⌋₊:ℝ) := by linarith [log_nonneg cast]
  exact add_le_add_left (pow_le_pow_left₀ P (by linarith) 2) _

theorem sampled_cost {s b t : ℝ} (tp : 0 < t) (sp : 0 ≤ s) (st : s ≤ 2*t)
    (bp : 1 ≤ b) (bt : b ≤ 2*t) :
    amplitude s * level b (width t) ≤ 2*scale t*logWeight t := by
  have w := window_log bp bt
  have pos := sqrt_pos.mpr (width_pos tp)
  calc
    _ = (amplitude s/sqrt (width t))*((1+log (⌊b⌋₊:ℝ))^2+1) := by unfold level;ring
    _ ≤ (2*scale t)*logWeight t := mul_le_mul (amplitude_balance tp sp st) w
      (by positivity) (mul_nonneg (by norm_num) (rpow_nonneg tp.le _))

theorem propagation_cost {t : ℝ} (tp : 1 ≤ t) :
    (4*t*width t)*(2*log (2*t)+1+|linearCoeff|) ≤
      (4*(1+|linearCoeff|))*scale t*logWeight t := by
  have tp' : 0 < t := by linarith
  have weight : 1 ≤ logWeight t := by unfold logWeight;nlinarith only [sq_nonneg (1+log (2*t))]
  have upper : 2*log (2*t)+1 ≤ logWeight t := by unfold logWeight;nlinarith only [sq_nonneg (log (2*t))]
  have cc := mul_le_mul_of_nonneg_left weight (abs_nonneg linearCoeff)
  have E : 2*log (2*t)+1+|linearCoeff| ≤ (1+|linearCoeff|)*logWeight t := by linarith only [cc,upper]
  rw [mul_assoc 4 t,(balance tp').1]
  calc
    _ ≤ 4*scale t*((1+|linearCoeff|)*logWeight t) := mul_le_mul_of_nonneg_left E (mul_nonneg (by norm_num) (rpow_nonneg tp'.le _))
    _ = _ := by ring

#print axioms DirichletDivisorProblem.VoronoiSmoothing.window_log
#print axioms DirichletDivisorProblem.VoronoiSmoothing.sampled_cost
#print axioms DirichletDivisorProblem.VoronoiSmoothing.propagation_cost
end DirichletDivisorProblem.VoronoiSmoothing
