import ThetaAtomlessResidualLaw

/-! Small closed neighborhoods of any countable compact set capture arbitrarily few prime theta residuals. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
namespace Arxiv.«2501.03234».ThetaHardyCountableObstruction
open ThetaAtomlessResidualLaw (frequency)
open ThetaPrimeLaw (empirical empirical_real_set)
open ThetaNaturalPrimeMeans (ProgressionMangoldt)

theorem neighborhoods (hAP : ProgressionMangoldt) {K : Set ℝ} (closed : IsClosed K) (count : K.Countable)
    {ε : ℝ} (he : 0<ε) : ∃ δ : ℝ,0<δ ∧ ∀ᶠ X : ℕ in atTop,frequency (cthickening δ K) X<ε := by
  obtain ⟨ν,weak,null,_,_⟩ := ThetaAtomlessResidualLaw.original hAP
  let : NullSingletonClass (ν:Measure ℝ) := null
  have limit := tendsto_measure_cthickening_of_isClosed (μ:=(ν:Measure ℝ))
    ⟨1,by norm_num,measure_ne_top _ _⟩ closed
  rw [count.measure_zero (ν:Measure ℝ)] at limit
  have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ee : 0<ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr he
  obtain ⟨n,hn,r⟩ := ((eventually_gt_atTop 0).and ((limit.comp inv).eventually_lt_const ee)).exists
  let δ := (n:ℝ)⁻¹
  let F := cthickening δ K
  have cl : IsClosed F := isClosed_cthickening
  let f (p : ℕ) := (S p:ℝ)/p-Real.log p/2
  have bound := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto weak cl
  have b := eventually_lt_of_limsup_lt (bound.trans_lt r)
  refine ⟨δ,inv_pos.mpr (Nat.cast_pos.mpr hn),?_⟩
  filter_upwards [b,eventually_ge_atTop 2] with X v large
  have small : (empirical f X:Measure ℝ).real F<ε := by
    rw [measureReal_def,←ENNReal.toReal_ofReal he.le]
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr v
  rw [empirical_real_set large f cl.measurableSet] at small
  exact small

end Arxiv.«2501.03234».ThetaHardyCountableObstruction
#print axioms Arxiv.«2501.03234».ThetaHardyCountableObstruction.neighborhoods
