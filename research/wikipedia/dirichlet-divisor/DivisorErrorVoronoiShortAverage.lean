import DivisorErrorVoronoiMovingCutoff
import DivisorErrorVoronoiHarmonicMass
/-! Cancellation for the actual truncated divisor cosine sum, including variation of its floor. -/
noncomputable section
open Finset Real MeasureTheory
namespace DirichletDivisorProblem.VoronoiSmoothing

theorem coefficient_wave {n : ℕ} (pn : 0 < n) {a b h : ℝ} (ab : a ≤ b) (len : b-a ≤ h) :
    |coeff n * wave n a b| ≤ sqrt h * ((n.divisors.card:ℝ)/n) := by
  have pos : (0:ℝ) < n := Nat.cast_pos.mpr pn
  have E : (n:ℝ)^(3/4:ℝ)*(n:ℝ)^(1/4:ℝ) = n := by rw [← rpow_add pos];norm_num
  have V := interpolated_wave pn ab len
  rw [abs_mul,abs_of_nonneg (show 0 ≤ coeff n by unfold coeff;positivity)]
  calc
    _ = ((n.divisors.card:ℝ)/n) * (|wave n a b| * (n:ℝ)^(1/4:ℝ)) := by
      unfold coeff
      field_simp [pos.ne',(rpow_pos_of_pos pos (3/4:ℝ)).ne']
      linear_combination -((n.divisors.card:ℝ) * (|wave n a b|)) * E
    _ ≤ _ := by simpa only [mul_comm (sqrt h)] using mul_le_mul_of_nonneg_left V (div_nonneg (Nat.cast_nonneg _) pos.le)

theorem short_average {a b : ℝ} (ab : a ≤ b) :
    |∫ t in a..b,polynomial t| ≤ sqrt (b-a)*(1+log (⌊b⌋₊:ℝ))^2 := by
  rw [polynomial_integral ab]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ n ∈ Icc 1 ⌊b⌋₊,sqrt (b-a)*((n.divisors.card:ℝ)/n) := by
      apply sum_le_sum
      intro n hn
      have np : 0 < n := (mem_Icc.mp hn).1
      have nb := (Nat.le_floor_iff' np.ne').mp (mem_Icc.mp hn).2
      exact coefficient_wave np (max_le ab nb) (sub_le_sub_left (le_max_left ..) _)
    _ = sqrt (b-a)*harmonicMass ⌊b⌋₊ := by rw [harmonicMass,mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (harmonic_mass _) (sqrt_nonneg _)

#print axioms DirichletDivisorProblem.VoronoiSmoothing.coefficient_wave
#print axioms DirichletDivisorProblem.VoronoiSmoothing.short_average
end DirichletDivisorProblem.VoronoiSmoothing
