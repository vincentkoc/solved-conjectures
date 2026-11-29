import CunninghamFactorialLocalError
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A telescoping majorant for the logarithmic lifting weights gives an
effective cutoff in the constant, independent of primitive-root density. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset Real Filter
noncomputable section

def tailPotential (x : ℝ) := (log x+1)/x

private theorem kernel_step {t : ℝ} (ht : 2 ≤ t) :
    log (t+1)/t^2 ≤ 4*(tailPotential t-tailPotential (t+1)) := by
  have pos : 0<t := by linarith
  have pt : 0<t+1 := by linarith
  have nn : 0 ≤ log t := log_nonneg (by linarith)
  have inc := log_le_sub_one_of_pos (div_pos pt pos)
  rw [log_div pt.ne' pos.ne'] at inc
  have step : (log (t+1)-log t)*t ≤ 1 := by
    calc
      _ ≤ ((t+1)/t-1)*t := mul_le_mul_of_nonneg_right inc pos.le
      _ = _ := by field_simp; ring
  have twice : log (t+1) ≤ 2*log t := by
    have h := log_le_log pt (show t+1 ≤ t^2 by nlinarith)
    simpa [log_pow] using h
  have major : log t/(t*(t+1)) ≤ tailPotential t-tailPotential (t+1) := by
    rw [tailPotential,tailPotential]
    field_simp [pos.ne',pt.ne']
    nlinarith [step]
  calc
    _ ≤ 2*log t/t^2 := div_le_div_of_nonneg_right twice (sq_nonneg _)
    _ ≤ 4*(log t/(t*(t+1))) := by
      field_simp [pos.ne',pt.ne']
      nlinarith [mul_nonneg nn (show 0 ≤ t-1 by linarith)]
    _ ≤ _ := by linarith

theorem liftWeight_log_nonneg (p : ℕ) : 0 ≤ liftWeight p * log p := by
  by_cases h : liftedAt p
  · rw [liftWeight,if_pos h]
    exact mul_nonneg (by positivity) (Real.log_natCast_nonneg p)
  · simp [liftWeight,h]

theorem liftWeight_step {p : ℕ} (h : 3 ≤ p) :
    liftWeight p*log p ≤ 4*(tailPotential (p-1)-tailPotential p) := by
  have hp : (3:ℝ) ≤ p := by exact_mod_cast h
  have b := kernel_step (t:=(p:ℝ)-1) (by linarith)
  rw [sub_add_cancel] at b
  by_cases a : liftedAt p
  · simpa [liftWeight,a,div_eq_mul_inv,mul_comm] using b
  · calc
      _ = 0 := by simp [liftWeight,a]
      _ ≤ log p/((p:ℝ)-1)^2 := div_nonneg (Real.log_natCast_nonneg p) (sq_nonneg _)
      _ ≤ _ := b

#print axioms liftWeight_step
end
end CunninghamChain.PairedFixedDivisor
