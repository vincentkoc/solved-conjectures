import ThetaHardySmoothDensity

/-! Uniform linear concentration and a matching linear lower bound on one open interval of a smooth probability law. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace Arxiv.«2501.03234».ThetaHardyDensityIntervals

theorem compare (μ : Measure ℝ) [IsProbabilityMeasure μ] (k : ℝ → ℝ) (hk : Continuous k)
    (pos : ∀ x,0≤k x) (compact : HasCompactSupport k)
    (eq : μ=volume.withDensity (fun x => ENNReal.ofReal (k x))) :
    ∃ (C η u v : ℝ),0<C ∧ 0<η ∧ u<v ∧ ∀ E : Set ℝ,MeasurableSet E →
      μ E≤ENNReal.ofReal C*volume E ∧ (E⊆Ioo u v → ENNReal.ofReal η*volume E≤μ E) := by
  obtain ⟨B,hB⟩ := (compact.isCompact_range hk).bddAbove
  have exists_pos : ∃ x,0<k x := by
    by_contra! neg
    have zero (x : ℝ) : k x=0 := le_antisymm (neg x) (pos x)
    have e := congrArg (fun m : Measure ℝ => m univ) eq
    simp [zero] at e
  obtain ⟨x,hx⟩ := exists_pos
  let η := k x/2
  have hη : 0<η := half_pos hx
  have un : {y | η<k y}∈𝓝 x := (isOpen_lt continuous_const hk).mem_nhds (by dsimp [η];linarith)
  obtain ⟨ε,εp,sub⟩ := Metric.mem_nhds_iff.mp un
  have lower {y} (hy : y∈Ioo (x-ε) (x+ε)) : η≤k y := by
    have hball : y∈Metric.ball x ε := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    exact le_of_lt (sub hball)
  refine ⟨max B 1,η,x-ε,x+ε,lt_of_lt_of_le zero_lt_one (le_max_right ..),hη,by linarith,?_⟩
  intro E me
  rw [eq,withDensity_apply _ me]
  constructor
  · calc _ ≤ ∫⁻ _ in E,ENNReal.ofReal (max B 1) :=
          lintegral_mono (fun y => ENNReal.ofReal_le_ofReal ((hB (mem_range_self y)).trans (le_max_left ..)))
         _ = _ := by simp
  · intro hE
    calc _ = ∫⁻ _ in E,ENNReal.ofReal η := by simp
         _ ≤ _ := by
           apply lintegral_mono_ae
           filter_upwards [ae_restrict_mem me] with y hy
           exact ENNReal.ofReal_le_ofReal (lower (hE hy))

#print axioms compare
end Arxiv.«2501.03234».ThetaHardyDensityIntervals
