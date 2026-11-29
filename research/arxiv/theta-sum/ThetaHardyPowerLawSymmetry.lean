import ThetaHardyPowerPrimeLaw

/-! Reflection symmetry of the limiting law of the original signed power moments. -/
noncomputable section
open Filter Real Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyPowerLawSymmetry
open ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaHardyPowerPrimeLaw
open ThetaProfiniteUnits ThetaPrimeLaw

theorem law_eq {d : ℝ} (hd : 0<d) :
    (haarLaw (markL1 hd) : Measure ℝ) = haar.map (mark d) := by
  apply Measure.map_congr
  exact (markIntegrable hd).coeFn_toL1

theorem symmetry {d : ℝ} (hd : 0<d) :
    Measure.map (fun t : ℝ => 2*center d-t) (haarLaw (markL1 hd) : Measure ℝ) =
      (haarLaw (markL1 hd) : Measure ℝ) := by
  rw [law_eq hd,Measure.map_map (by fun_prop) (continuous_mark hd).measurable]
  have h : (fun t : ℝ => 2*center d-t) ∘ mark d = mark d ∘ (fun x : G => opposite*x) :=
    funext (fun x => (reflect hd x).symm)
  rw [h,← Measure.map_map (continuous_mark hd).measurable (measurable_const_mul opposite),
    (measurePreserving_mul_left haar opposite).map_eq]

theorem compact_support {d : ℝ} (hd : 0<d) :
    (haarLaw (markL1 hd) : Measure ℝ) (Set.range (mark d))ᶜ=0 := by
  rw [law_eq hd,Measure.map_apply (continuous_mark hd).measurable
    (isCompact_range (continuous_mark hd)).isClosed.measurableSet.compl]
  simp

#print axioms symmetry
#print axioms compact_support
end Arxiv.«2501.03234».ThetaHardyPowerLawSymmetry
