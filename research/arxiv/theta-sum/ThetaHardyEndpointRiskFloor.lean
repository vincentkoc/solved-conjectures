import ThetaHardyLatticeDecoder
import ThetaResidualHaarGraph
import ThetaHardyMellinPrimeEndpoint

/-! Any uniformly bounded predictor misses a positive amount of endpoint energy on every reduced class. -/
noncomputable section
open Filter Topology MeasureTheory Set Real
namespace Arxiv.«2501.03234».ThetaHardyEndpointRiskFloor
open ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaHardyEndpointPrimeSquares ThetaHardyMellinPrimeEndpoint
open ThetaPrimeLaw ThetaProfiniteUnits ThetaConditionalHaar ThetaNaturalPrimeMeans ThetaShortConditionalLaw
open ThetaHardyLatticeDecoder ThetaDiagonalConstant ThetaResidualHaarGraph

def outside (q r : ℕ) (B : ℝ) := fibre q r ∩ {x | B+1<endpoint x}
lemma measurable (q r : ℕ) (B : ℝ) : MeasurableSet (outside q r B) :=
  (ThetaConditionalHaar.measurable q r).inter (measurableSet_lt measurable_const (Lp.stronglyMeasurable endpoint).measurable)

theorem mass (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q) (B : ℝ) :
    0<haar.real (outside q r B) := by
  obtain ⟨F,hF,hx⟩ := ThetaHardyLatticeDecoder.represents (d:=1) (by norm_num)
  have hY := hx.trans (decodes (d:=1) (by norm_num))
  let y := diagonalConstant+B+2
  let V := Metric.ball y 1
  have m : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hc := ThetaShortConditionalLaw.positive hAP hq hr hu
  have b := ThetaClassResidualLaws.full_support hAP hq hr hu hF y (d:=1) (by norm_num)
  have p : 0<(graph F : Measure (G×ℝ)).real (fibre q r ×ˢ V) := by
    rw [rectangle F hc m]
    exact mul_pos (ENNReal.toReal_pos hc (measure_ne_top _ _)) (ENNReal.toReal_pos b.ne' (measure_ne_top _ _))
  apply p.trans_le
  change (Measure.map (fun x : G => (x,F x)) haar).real (fibre q r ×ˢ V)≤haar.real (outside q r B)
  have hm : Measurable (fun x : G => (x,F x)) := measurable_id.prodMk (Lp.stronglyMeasurable F).measurable
  simp only [measureReal_def,Measure.map_apply hm ((ThetaConditionalHaar.measurable q r).prod m)]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hY] with x hy
  rintro ⟨h₁,h₂⟩
  change dist (F x) y<1 at h₂
  rw [Real.dist_eq,abs_lt,hy] at h₂
  exact ⟨h₁,by change B+1<endpoint x;dsimp [y] at h₂;linarith only [h₂.1]⟩

theorem cost (q r : ℕ) (B : ℝ) (Y : H) (hY : ∀ᵐ x ∂haar,Y x≤B) :
    haar.real (outside q r B)≤‖mask q r (endpoint-Y)‖^2 := by
  let E := outside q r B
  let U := mask q r (endpoint-Y)
  have hm := measurable q r B
  rw [←haar_square,←integral_indicator_one hm]
  apply integral_mono_ae ((integrable_const (1:ℝ)).indicator hm) (Lp.memLp U).integrable_sq
  filter_upwards [mask_ae q r (endpoint-Y),Lp.coeFn_sub endpoint Y,hY] with x h₁ h₂ h₃
  by_cases hx : x∈E
  · rw [indicator_of_mem hx,h₁,indicator_of_mem hx.1,h₂,Pi.sub_apply]
    have h₄ : B+1<endpoint x := hx.2
    nlinarith only [h₄,h₃,sq_nonneg (endpoint x-Y x-1)]
  · rw [indicator_of_notMem hx]
    exact sq_nonneg _

#print axioms mass
#print axioms cost
end Arxiv.«2501.03234».ThetaHardyEndpointRiskFloor
