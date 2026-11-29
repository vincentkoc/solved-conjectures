import ThetaHardyBandLayers
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Integrate decreasing tail counts on a compact positive band for an arbitrary denominator filter. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyBandUniformity

variable {ι : Type*} {l : Filter ι} {F : ι → ℝ → ℝ} {g : ℝ → ℝ}

theorem uniform (mono : ∀ᶠ i in l,Antitone (F i))
    (cont : ∀ x : ℝ,0<x → ContinuousAt g x)
    (point : ∀ x : ℝ,0<x → Tendsto (fun i => F i x) l (𝓝 (g x))) {a b : ℝ} (ha : 0<a) :
    TendstoUniformlyOn F g l (Icc a b) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε e x hx
  have xp := ha.trans_le hx.1
  have ep : 0<ε/4 := by positivity
  obtain ⟨δ,dp,c⟩ := Metric.continuousAt_iff.mp (cont x xp) (ε/4) ep
  let d := min δ x/2
  have dh : 0<d := half_pos (lt_min dp xp)
  have dl : d<δ := by dsimp [d];linarith only [min_le_left δ x,dp]
  have dx : d<x := by dsimp [d];linarith only [min_le_right δ x,xp]
  have near {v : ℝ} (left : x-d≤v) (right : v≤x+d) : |g v-g x|<ε/4 := by
    apply c
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith only [left,right,dl]
  have nl := near (v:=x-d) le_rfl (by linarith)
  have nr := near (v:=x+d) (by linarith) le_rfl
  refine ⟨Ioo (x-d) (x+d),mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)),?_⟩
  filter_upwards [mono,(Metric.tendsto_nhds.mp (point (x-d) (by linarith)) _ ep),
    (Metric.tendsto_nhds.mp (point (x+d) (by linarith)) _ ep)] with i anti atL atR y hy
  have ny := near hy.1.le hy.2.le
  rw [Real.dist_eq,abs_lt] at atL atR ⊢
  rw [abs_lt] at nl nr ny
  have u := anti hy.1.le
  have v := anti hy.2.le
  constructor <;> linarith

theorem integral (mono : ∀ᶠ i in l,Antitone (F i))
    (cont : ∀ x : ℝ,0<x → ContinuousAt g x)
    (point : ∀ x : ℝ,0<x → Tendsto (fun i => F i x) l (𝓝 (g x))) {a b : ℝ} (ha : 0<a) (ab : a≤b) :
    Tendsto (fun i => ∫ x in a..b,F i x) l (𝓝 (∫ x in a..b,g x)) := by
  have uni := uniform mono cont point (b:=b) ha
  have gi : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    exact fun x hx => (cont x (ha.trans_le hx.1)).continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let δ := ε/(b-a+1)
  have hp : 0<b-a+1 := by linarith
  have dp : 0<δ := div_pos e hp
  filter_upwards [mono,Metric.tendstoUniformlyOn_iff.mp uni δ dp] with i fi close
  rw [Real.dist_eq,←intervalIntegral.integral_sub fi.intervalIntegrable gi,←Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=δ)
    (f:=fun x => F i x-g x) (by
      intro x hx
      rw [uIoc_of_le ab] at hx
      simpa [Real.dist_eq,abs_sub_comm] using (close x ⟨hx.1.le,hx.2⟩).le)
  rw [abs_of_nonneg (sub_nonneg.mpr ab)] at h
  apply h.trans_lt
  have eq : δ*(b-a+1)=ε := div_mul_cancel₀ _ hp.ne'
  linarith only [eq,dp]

end Arxiv.«2501.03234».ThetaHardyBandUniformity
#print axioms Arxiv.«2501.03234».ThetaHardyBandUniformity.integral
