import ThetaQuadraticLawDistance
import Mathlib.Probability.CDF
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A continuous real CDF turns small Lévy–Prokhorov distance into a bound uniform over all thresholds. -/
namespace Arxiv.«2501.03234».ThetaUniformClassCDF
open Filter Topology Set Metric MeasureTheory ProbabilityTheory
noncomputable section

theorem uniform (ν : Measure ℝ) [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) :
    UniformContinuous (cdf ν) := by
  let g := fun x : ℝ => min 1 (max 0 x)
  have ug : UniformContinuous g :=
    lipschitzWith_min.uniformContinuous.comp (uniformContinuous_const.prodMk
      (lipschitzWith_max.uniformContinuous.comp (uniformContinuous_const.prodMk uniformContinuous_id)))
  have bot : Tendsto g atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr';filter_upwards [eventually_le_atBot (0:ℝ)] with x hx
    simp [g,max_eq_left hx]
  have top : Tendsto g atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simp [g,max_eq_right (zero_le_one.trans hx),min_eq_left hx]
  let f := fun x => cdf ν x-g x
  have van : Tendsto f (cocompact ℝ) (𝓝 0) := by
    rw [cocompact_eq_atBot_atTop,tendsto_sup]
    exact ⟨by simpa only [sub_self] using (tendsto_cdf_atBot ν).sub bot,
      by simpa only [sub_self] using (tendsto_cdf_atTop ν).sub top⟩
  have uf : UniformContinuous f := (hc.sub ug.continuous).uniformContinuous_of_tendsto_cocompact van
  simpa only [f,Pi.sub_apply,sub_add_cancel] using uf.add ug

theorem shifted (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) (near : levyProkhorovDist μ ν < r) (x : ℝ) :
    cdf μ x ≤ cdf ν (x+r)+r := by
  have he : levyProkhorovEDist μ ν < ENNReal.ofReal r :=
    (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_lt_top μ ν).ne).mpr near
  have M := left_measure_le_of_levyProkhorovEDist_lt he (measurableSet_Iic (a:=x))
  rw [ENNReal.toReal_ofReal hr.le] at M
  have sub : thickening r (Iic x) ⊆ Iic (x+r) := by
    intro t ht
    obtain ⟨y,hy,hd⟩ := (mem_thickening_iff_exists_edist_lt _ _).mp ht
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg,Real.dist_eq,abs_lt] at hd
    change y ≤ x at hy;change t ≤ x+r;linarith only [hy,hd.2]
  have S := M.trans (add_le_add (measure_mono sub) le_rfl)
  have A := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.ofReal_ne_top⟩) S
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hr.le] at A
  simpa only [cdf_eq_real,measureReal_def] using A

theorem nearby (ν : Measure ℝ) [IsProbabilityMeasure ν] (hc : Continuous (cdf ν)) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ,0 < r ∧ ∀ μ : ProbabilityMeasure ℝ,levyProkhorovDist (μ : Measure ℝ) ν < r →
      ∀ x : ℝ,|cdf (μ : Measure ℝ) x-cdf ν x| < ε := by
  obtain ⟨δ,hd,H⟩ := Metric.uniformContinuous_iff.mp (uniform ν hc) (ε/2) (half_pos he)
  let r := min (δ/2) (ε/4)
  have hr : 0 < r := lt_min (half_pos hd) (by positivity)
  have hδ : r < δ := (min_le_left ..).trans_lt (half_lt_self hd)
  have hε : r ≤ ε/4 := min_le_right ..
  refine ⟨r,hr,?_⟩;intro μ hμ x
  have U := shifted (μ:Measure ℝ) ν hr hμ x
  have L := shifted ν (μ:Measure ℝ) hr ((levyProkhorovDist_comm ..).trans_lt hμ) (x-r)
  rw [sub_add_cancel] at L
  have e₁ := H (a:=x+r) (b:=x) (by rwa [Real.dist_eq,add_sub_cancel_left,abs_of_pos hr])
  have e₂ := H (a:=x) (b:=x-r) (by rwa [Real.dist_eq,sub_sub_cancel,abs_of_pos hr])
  rw [Real.dist_eq,abs_lt] at e₁ e₂
  rw [abs_lt];constructor <;> linarith only [U,L,e₁.2,e₂.2,hε,he]

#print axioms uniform
#print axioms shifted
#print axioms nearby
end
end Arxiv.«2501.03234».ThetaUniformClassCDF
