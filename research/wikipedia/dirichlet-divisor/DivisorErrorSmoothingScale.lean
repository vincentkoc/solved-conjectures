import FormalConjectures.Wikipedia.DirichletDivisorProblem
/-! The smoothing width in square-root coordinates and its balancing identities. -/
noncomputable section
open Real
namespace DirichletDivisorProblem.VoronoiSmoothing

def width (t : ℝ) := t^(-(1/3:ℝ))
def scale (t : ℝ) := t^(2/3:ℝ)
def logWeight (t : ℝ) := (1+log (2*t))^2+1
def amplitude (s : ℝ) := (s^2)^((1:ℝ)/4)/(π*sqrt 2)

theorem width_pos {t : ℝ} (tp : 0 < t) : 0 < width t := rpow_pos_of_pos tp _

theorem width_le_one {t : ℝ} (tp : 1 ≤ t) : width t ≤ 1 := by
  simpa only [width,rpow_zero] using rpow_le_rpow_of_exponent_le tp (by norm_num : -(1/3:ℝ) ≤ 0)

theorem balance {t : ℝ} (tp : 0 < t) :
    t*width t=scale t ∧ sqrt t / sqrt (width t)=scale t := by
  constructor
  · unfold width scale
    conv_lhs => lhs;rw [←rpow_one t]
    rw [←rpow_add tp]
    norm_num
  · unfold width scale
    simp only [sqrt_eq_rpow]
    rw [←rpow_mul tp.le,←rpow_sub tp]
    norm_num

theorem amplitude_bounds {t s : ℝ} (tp : 0 < t) (sp : 0 ≤ s) (st : s ≤ 2*t) :
    0 ≤ amplitude s ∧ amplitude s ≤ 2*sqrt t := by
  have a : (s^2)^((1:ℝ)/4)=sqrt s := by
    rw [←rpow_natCast _ 2,←rpow_mul sp,sqrt_eq_rpow]
    norm_num
  unfold amplitude
  rw [a]
  have D : (1:ℝ) ≤ π*sqrt 2 := by
    have h : (1:ℝ) ≤ sqrt 2 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) pi_pos.le,pi_gt_three]
  refine ⟨by positivity,(div_le_self (sqrt_nonneg _) D).trans ?_⟩
  calc
    sqrt s ≤ sqrt (2*t) := sqrt_le_sqrt st
    _ = sqrt 2*sqrt t := sqrt_mul (by norm_num) _
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_sqrt (by norm_num : 0 ≤ (2:ℝ)),sqrt_nonneg 2]) (sqrt_nonneg _)

theorem amplitude_balance {t s : ℝ} (tp : 0 < t) (sp : 0 ≤ s) (st : s ≤ 2*t) :
    amplitude s / sqrt (width t) ≤ 2*scale t := by
  rw [← (balance tp).2,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (amplitude_bounds tp sp st).2 (sqrt_nonneg _)

theorem residual_scale {t s : ℝ} (tp : 0 < t) (sp : 0 ≤ s) (st : s ≤ 2*t) :
    (s^2)^(1/3:ℝ) ≤ 2*scale t := by
  rw [←rpow_natCast _ 2,←rpow_mul sp,show ((2:ℕ):ℝ)*(1/3)=2/3 by norm_num]
  calc
    _ ≤ (2*t)^(2/3:ℝ) := rpow_le_rpow sp st (by norm_num)
    _ = (2:ℝ)^(2/3:ℝ)*scale t := mul_rpow (by norm_num) tp.le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2/3:ℝ) ≤ 1)) (rpow_nonneg tp.le _)

#print axioms DirichletDivisorProblem.VoronoiSmoothing.width_pos
#print axioms DirichletDivisorProblem.VoronoiSmoothing.width_le_one
#print axioms DirichletDivisorProblem.VoronoiSmoothing.balance
#print axioms DirichletDivisorProblem.VoronoiSmoothing.amplitude_bounds
#print axioms DirichletDivisorProblem.VoronoiSmoothing.amplitude_balance
#print axioms DirichletDivisorProblem.VoronoiSmoothing.residual_scale
end DirichletDivisorProblem.VoronoiSmoothing
