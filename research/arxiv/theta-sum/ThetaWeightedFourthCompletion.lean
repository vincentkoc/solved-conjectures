import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Weighted fourth-moment completion using the mass and the maximum of the Fourier weights. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaWeightedFourthCompletion

lemma second {ι : Type*} (s : Finset ι) (w f : ι → ℝ) (hw : ∀ i∈s,0≤w i) :
    (∑ i∈s,w i*f i)^2≤(∑ i∈s,w i)*(∑ i∈s,w i*(f i)^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq s (fun i => sqrt (w i)) (fun i => sqrt (w i)*f i)
  have A (i : ι) (m : i∈s) : sqrt (w i)*(sqrt (w i)*f i)=w i*f i := by
    rw [←mul_assoc,Real.mul_self_sqrt (hw i m)]
  have B (i : ι) (m : i∈s) : (sqrt (w i)*f i)^2=w i*(f i)^2 := by rw [mul_pow,sq_sqrt (hw i m)]
  rwa [sum_congr rfl A,sum_congr rfl (fun i m => sq_sqrt (hw i m)),sum_congr rfl B] at cs

theorem fourth {ι : Type*} (s : Finset ι) (w f : ι → ℝ) {M : ℝ} (hw : ∀ i∈s,0≤w i)
    (hm : ∀ i∈s,w i≤M) :
    (∑ i∈s,w i*f i)^4≤(∑ i∈s,w i)^3*M*(∑ i∈s,(f i)^4) := by
  let W := ∑ i∈s,w i
  have wp : 0≤W := sum_nonneg hw
  have A := second s w f hw
  have B := second s w (fun i => (f i)^2) hw
  have cap : (∑ i∈s,w i*(f i)^4)≤M*∑ i∈s,(f i)^4 := by
    rw [mul_sum]
    exact sum_le_sum (fun i m => mul_le_mul_of_nonneg_right (hm i m) (by positivity))
  have eq (i : ι) : ((f i)^2)^2=(f i)^4 := by ring
  simp_rw [eq] at B
  calc (∑ i∈s,w i*f i)^4 = ((∑ i∈s,w i*f i)^2)^2 := by ring
       _ ≤ (W*(∑ i∈s,w i*(f i)^2))^2 := pow_le_pow_left₀ (sq_nonneg _) A 2
       _ ≤ W^2*(W*(∑ i∈s,w i*(f i)^4)) := by rw [mul_pow];exact mul_le_mul_of_nonneg_left B (sq_nonneg _)
       _ ≤ W^2*(W*(M*∑ i∈s,(f i)^4)) := by gcongr
       _ = _ := by ring

end Arxiv.«2501.03234».ThetaWeightedFourthCompletion
#print axioms Arxiv.«2501.03234».ThetaWeightedFourthCompletion.fourth
