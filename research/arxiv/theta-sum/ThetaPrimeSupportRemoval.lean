import ThetaRemainingNegativeRows
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A uniform pointwise error for dropping all rows supported on prescribed primes. -/
namespace Arxiv.«2501.03234».ThetaPrimeSupportRemoval
open Finset Real ThetaNegativeDivisorRows ThetaRemainingNegativeRows
open ThetaPrimeSupportEnvelope ThetaCotangentTriangle
noncomputable section

theorem original {p : ℕ} (hp : 0<p) (P : Finset ℕ) (hP : ∀ q∈P,q.Prime) :
    |lowerTriangle p-∑ j∈outside p P,row p j|≤476*(p:ℝ)*(log (5+P.card*log (p:ℝ)))^2 := by
  let z : ℝ := P.card*log (p:ℝ)
  let y := ⌈4+z⌉₊
  have hpos : 0≤z := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by exact_mod_cast hp))
  have hl : 4+z≤(y:ℝ) := Nat.le_ceil _
  have hu : (y:ℝ)≤5+z := by
    have h := Nat.ceil_lt_add_one (show 0≤4+z by linarith)
    change (y:ℝ)<4+z+1 at h
    linarith
  have hy : 0 < y := by exact_mod_cast (show 0<(y:ℝ) by linarith)
  have hlog : 1≤log (y:ℝ) := by
    have h := log_le_log (show (0:ℝ)<2^2 by norm_num) (show (2:ℝ)^2≤(y:ℝ) by nlinarith only [hpos,hl])
    rw [log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    nlinarith only [h,log_two_gt_d9]
  have hM := (ThetaDivisorBudget.bounds (positive hP p) hy
    ((log_bound hP hp).trans (by change z≤(y:ℝ);linarith)) hlog).2
  have hsq := pow_le_pow_left₀ (show 0≤log (y:ℝ) by linarith) (log_le_log (Nat.cast_pos.mpr hy) hu) 2
  have he : lowerTriangle p=(∑ j∈inside p P,row p j)+(∑ j∈outside p P,row p j) := by
    simpa only [inside,outside,total] using
      (sum_filter_add_sum_filter_not (range (p/2)) (fun j => (2*j+1).primeFactors⊆P) (fun j => row p j)).symm
  rw [he,add_sub_cancel_right]
  apply ((abs_sum_le_sum_abs ..).trans (inside_cost hP)).trans
  change 2*(p:ℝ)*ThetaDivisorLogMean.logMass (envelope P p)≤476*(p:ℝ)*(log (5+z))^2
  nlinarith only [mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg p (α:=ℝ)),
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg p (α:=ℝ))]

#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeSupportRemoval
