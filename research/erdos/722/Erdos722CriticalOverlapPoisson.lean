import Erdos722ScaledCouplingError
import Erdos722SteinerPoissonComparison

/-! Uniform quantitative Poisson law for the common blocks of two prescribed Steiner systems. -/
namespace Erdos722.PoissonOverlap
open Finset Equiv GlobalOverlap
noncomputable section

def poissonErrorConstant (t : ℕ) : ℝ := 4*(2*exposureConstant t+(t:ℝ)^2)

/-- The sum of the absolute atom errors is twice total variation distance. -/
theorem critical_overlap_poisson {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (ht : 0<t)
    (large : 8*t≤v) (quadratic : 2*t^2≤v) :
    (v:ℝ)*(∑' j,|relabellingAtom D T j-poissonAtom (criticalRate t) j|) ≤ poissonErrorConstant t := by
  let A := couplingError D T/((v.choose (2*t):ℝ)*Fintype.card (Perm (Fin v)))
  let b := |overlapMean (2*t) D T-criticalRate t|
  have rate := critical_rate_half ht
  have mean := critical_mean_error d e ht (by omega) quadratic
  have comp := poisson_comparison d.1 e.1 (by omega) rate.1.le (by linarith only [rate.2])
  rw [mul_div_assoc] at comp
  have mass : (v:ℝ)*A≤exposureConstant t := scaled_coupling_error d e ht (by omega) mean.1
  have drift : (v:ℝ)*b≤(t:ℝ)^2 := mean.2
  have den : 0<1-criticalRate t := by linarith only [rate.2]
  have nn : 0≤2*exposureConstant t+(t:ℝ)^2 := by unfold exposureConstant; positivity
  calc
    _ ≤ (v:ℝ)*(2*((2*A+b)/(1-criticalRate t))) := mul_le_mul_of_nonneg_left comp (by positivity)
    _ = (2*(2*((v:ℝ)*A)+(v:ℝ)*b))/(1-criticalRate t) := by ring
    _ ≤ poissonErrorConstant t := by
      apply (div_le_iff₀ den).2
      unfold poissonErrorConstant
      nlinarith only [mass,drift,mul_nonneg nn (sub_nonneg.mpr rate.2)]

#print axioms poissonErrorConstant
#print axioms critical_overlap_poisson
end
end Erdos722.PoissonOverlap