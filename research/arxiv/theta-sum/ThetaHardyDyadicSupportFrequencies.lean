import ThetaHardyAllDegreeLaws

/-! Every open interval hit by the signed Hardy profile has positive limiting frequency in each dyadic prime class. -/
noncomputable section
open Filter Topology Set MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyDyadicSupportFrequencies
open ThetaHardyDegreeFrequencies ThetaHardyPowerDyadic ThetaNaturalPrimeMeans ThetaHardyPowerPrimeLaw
open ThetaHardyPowerFunction ThetaProfiniteUnits ThetaPrimeLaw ThetaShortConditionalLaw

theorem open_frequency (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d)
    {E : Set ℝ} (ho : IsOpen E) (hc : (frontier E).Countable) {x : G} (hx : mark d x∈E) :
    ∃ D : ℝ, 0<D ∧ ∀ {k r : ℕ}, r.Coprime (2^k) → r<2^k →
      Tendsto (frequency (2^k) r d E) atTop (𝓝 D) := by
  let ν := haarLaw (markL1 hd)
  have pos := (ThetaHardyPowerIdentity.support_open hd ho).mpr ⟨x,hx⟩
  refine ⟨(ν:Measure ℝ).real E,ENNReal.toReal_pos pos.ne' (measure_ne_top _ _),?_⟩
  intro k r hr hlt
  have q : 0<2^k := by positivity
  have eq := tendsto_nhds_unique (ordinary hAP q hlt hr (ThetaHardyPowerPrimeLaw.represents hd))
    (dyadic_law hAP hr hlt hd)
  have H := ThetaHardyDegreeFrequencies.original hAP q hlt hr hd (ThetaHardyAllDegreeHolder.outside hd) ho.measurableSet hc
  rwa [eq] at H

#print axioms open_frequency
end Arxiv.«2501.03234».ThetaHardyDyadicSupportFrequencies
