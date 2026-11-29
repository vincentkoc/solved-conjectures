import ThetaFiniteHardyObservables
import ThetaResidualHaarGraph

/-! Subtracting a continuous function from the residual preserves full support in every fixed class. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Arxiv.«2501.03234».ThetaContinuousErrorSupport
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaShortConditionalLaw ThetaConditionalHaar ThetaFiniteHardyObservables

lemma fibre_open (q r : ℕ) : IsOpen (fibre q r) := by
  have e : fibre q r=code q ⁻¹' {r} := by
    ext x
    change (if code q x=r then (1:ℝ) else 0)=1 ↔ code q x∈({r}:Set ℕ)
    by_cases h : code q x=r <;> simp [h]
  rw [e]
  exact (isOpen_discrete _).preimage (code_cont _)

theorem original (hAP : ProgressionMangoldt) {F H : G →₁[haar] ℝ} (hF : Represents residual F)
    {g : G → ℝ} (hg : Continuous g) (hH : (fun x => H x)=ᵐ[haar]fun x => F x-g x)
    {q r : ℕ} (hc : haar (fibre q r)≠0) {V : Set ℝ} (ho : IsOpen V) (hn : V.Nonempty) :
    0<(law H hc : Measure ℝ) V := by
  let C := fibre q r
  let f (z : G×ℝ) := z.2-g z.1
  let W : Set (G×ℝ) := Prod.fst ⁻¹' C ∩ f ⁻¹' V
  have cf : Continuous f := continuous_snd.sub (hg.comp continuous_fst)
  have oW : IsOpen W := ((fibre_open q r).preimage continuous_fst).inter (ho.preimage cf)
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hc
  obtain ⟨y,hy⟩ := hn
  have ne : W.Nonempty := ⟨(x,y+g x),hx,by change y+g x-g x∈V;simpa only [add_sub_cancel_right] using hy⟩
  have J := ThetaResidualHaarGraph.full_support hAP hF oW ne
  have mF := (Lp.stronglyMeasurable F).measurable
  change 0<(Measure.map (fun x : G => (x,F x)) haar) W at J
  have mp : Measurable (fun x : G => (x,F x)) := measurable_id.prodMk mF
  have mg : Measurable (fun x : G => F x-g x) := mF.sub hg.measurable
  rw [Measure.map_apply mp oW.measurableSet] at J
  change 0<(Measure.map (fun x => H x) (cond haar C)) V
  rw [Measure.map_congr (hH.filter_mono cond_absolutelyContinuous.ae_le),
    Measure.map_apply mg ho.measurableSet,cond_apply (ThetaConditionalHaar.measurable q r)]
  exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) J.ne'

#print axioms original
end Arxiv.«2501.03234».ThetaContinuousErrorSupport
