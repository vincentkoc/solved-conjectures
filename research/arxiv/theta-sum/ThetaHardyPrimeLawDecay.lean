import ThetaHardyClassOrbit
import ThetaHardyStretchedDecay
import ThetaHardySquareDensity
import ThetaHardyPowerLawSymmetry

/-! Stretched exponential characteristic-function estimates for the global and fixed-class prime laws. -/
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory Set
namespace Arxiv.«2501.03234».ThetaHardyPrimeLawDecay
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPowerPrimeLaw ThetaHardyHaarFrequency
open ThetaHardyLawFourierSamples ThetaConditionalHaar ThetaHardyInvariantFrequency ThetaPrimeLaw

theorem frequencies {d : ℝ} (hd : 0<d) : ∃ c : ℝ,0<c ∧
    (∀ᶠ t : ℝ in atTop,‖charFun (law hd) t‖≤exp (-c*(t^((1+d)⁻¹)/log t))) ∧
    ∀ (q r : ℕ),0<q → ∀ hc : haar (fibre q r)≠0,∀ᶠ t : ℝ in atTop,
      ‖charFun (ThetaShortConditionalLaw.law (markL1 hd) hc).toMeasure t‖≤exp (-c*(t^((1+d)⁻¹)/log t)) := by
  obtain ⟨c,cp,H⟩ := ThetaHardyStretchedDecay.decay hd
  refine ⟨c,cp,?_,?_⟩
  · simpa only [canonical,transform,frequency] using H haar 0 (fun s _ => measurePreserving_mul_left haar _)
  · intro q r hq hc
    let : IsProbabilityMeasure (cond haar (fibre q r)) := cond_isProbabilityMeasure hc
    simpa only [ThetaHardyClassOrbit.characteristic] using H (cond haar (fibre q r)) q (ThetaHardyClassOrbit.preserving hq r)

theorem restriction {d : ℝ} (hd : 0<d) {q r : ℕ} (hc : haar (fibre q r)≠0) :
    (ThetaShortConditionalLaw.law (markL1 hd) hc).toMeasure ≪ law hd := by
  let F := markL1 hd
  have m := (Lp.stronglyMeasurable F).measurable
  apply Measure.AbsolutelyContinuous.mk
  intro E me zero
  change haar.map (fun x => F x) E=0 at zero
  change (cond haar (fibre q r)).map (fun x => F x) E=0
  rw [Measure.map_apply m me] at zero ⊢
  exact cond_absolutelyContinuous zero

#print axioms frequencies
#print axioms restriction
end Arxiv.«2501.03234».ThetaHardyPrimeLawDecay
