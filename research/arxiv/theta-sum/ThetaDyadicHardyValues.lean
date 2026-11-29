import ThetaFiniteHardyObservables
import ThetaHardyQuadraticPrimeBands

/-! Every reduced dyadic class supports each open band attained by one signed Hardy moment. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Arxiv.«2501.03234».ThetaDyadicHardyValues
open ThetaHardyPowerDyadic ThetaHardyDegreeFrequencies ThetaShortConditionalLaw ThetaNaturalPrimeMeans
open ThetaFiniteHardyObservables ThetaConditionalHaar ThetaHardyPowerPrimeLaw ThetaHardyPowerFunction
open ThetaHardyPowerIdentity ThetaProfiniteUnits ThetaPrimeLaw ThetaPrimeUnitNeighborhoods

theorem attainable (hAP : ProgressionMangoldt) {k r : ℕ} (hr : r.Coprime (2^k)) (hlt : r<2^k)
    {d : ℝ} (hd : 0<d) {V : Set ℝ} (hv : IsOpen V) {z : G} (hz : mark d z∈V) :
    ∃ x : G,code (2^k) x=r ∧ mark d x∈V := by
  let q := 2^k
  have hq : 0<q := by dsimp [q];positivity
  have hc := positive hAP hq hlt hr
  have eq := tendsto_nhds_unique (ordinary hAP hq hlt hr (ThetaHardyPowerPrimeLaw.represents hd))
    (dyadic_law hAP hr hlt hd)
  have h := (support_open hd hv).mpr ⟨z,hz⟩
  rw [← eq] at h
  change 0 < (Measure.map (fun x => markL1 hd x) (cond haar (fibre q r))) V at h
  have ae : (fun x => markL1 hd x) =ᵐ[cond haar (fibre q r)] mark d :=
    ((markIntegrable hd).coeFn_toL1).filter_mono cond_absolutelyContinuous.ae_le
  rw [Measure.map_congr ae,Measure.map_apply (continuous_mark hd).measurable hv.measurableSet,
    cond_apply (ThetaConditionalHaar.measurable q r)] at h
  have pos : haar (fibre q r ∩ mark d ⁻¹' V)≠0 := by
    intro v;rw [v,mul_zero] at h;exact h.false
  obtain ⟨x,hx,hm⟩ := nonempty_of_measure_ne_zero pos
  refine ⟨x,?_,hm⟩
  change (if code q x=r then (1:ℝ) else 0)=1 at hx
  split_ifs at hx with e
  · exact e
  · norm_num at hx

#print axioms attainable
end Arxiv.«2501.03234».ThetaDyadicHardyValues
