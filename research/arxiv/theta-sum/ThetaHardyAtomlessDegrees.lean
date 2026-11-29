import ThetaHardyCollisionDegrees
import ThetaShortConditionalLaw

/-! Outside countably many positive degrees the signed Hardy law and all its fixed-class
restrictions have no atoms. -/
noncomputable section
open Filter Topology MeasureTheory Set ProbabilityTheory
namespace Arxiv.«2501.03234».ThetaHardyAtomlessDegrees
open ThetaProfiniteUnits ThetaPrimeLaw ThetaHardyPowerPrimeLaw ThetaHardyPowerFunction
open ThetaHardyCollisionDegrees ThetaShortConditionalLaw ThetaConditionalHaar

def exceptional := {d : ℝ | 0<d ∧ 0<collision d}

theorem countable : exceptional.Countable := exceptional_countable

theorem atomless {d : ℝ} (hd : 0<d) (he : d∉exceptional) : NullSingletonClass (haarLaw (markL1 hd) : Measure ℝ) := by
  constructor
  intro t
  change (Measure.map (fun x => markL1 hd x) haar) {t}=0
  have rep : (fun x => markL1 hd x)=ᵐ[haar]mark d := (markIntegrable hd).coeFn_toL1
  rw [Measure.map_congr rep,Measure.map_apply (continuous_mark hd).measurable (measurableSet_singleton t)]
  have z : collision d=0 := le_antisymm (not_lt.mp (fun h => he ⟨hd,h⟩)) measureReal_nonneg
  have H := singleton_sq d t
  rw [z] at H
  by_contra h
  have hp : 0<haar.real (mark d ⁻¹' {t}) := ENNReal.toReal_pos h (measure_ne_top _ _)
  exact (not_lt.mpr H) (sq_pos_of_pos hp)

theorem restricted {d : ℝ} (hd : 0<d) (he : d∉exceptional) {q r : ℕ}
    (hc : haar (fibre q r)≠0) : NullSingletonClass (law (markL1 hd) hc : Measure ℝ) := by
  let := atomless hd he
  have m := (Lp.stronglyMeasurable (markL1 hd)).measurable
  constructor
  intro t
  have z := measure_singleton (μ:=(haarLaw (markL1 hd) : Measure ℝ)) t
  change (Measure.map (fun x => markL1 hd x) haar) {t}=0 at z
  change (Measure.map (fun x => markL1 hd x) (cond haar (fibre q r))) {t}=0
  rw [Measure.map_apply m (measurableSet_singleton t)] at z ⊢
  exact cond_absolutelyContinuous z

#print axioms countable
#print axioms atomless
#print axioms restricted
end Arxiv.«2501.03234».ThetaHardyAtomlessDegrees
