import ThetaHardyInfiniteLatticeLaw

/-! Every open neighborhood of possible lattice readings attains residuals in every open interval with positive Haar probability. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaFixedHardyLatticeReconstruction
open ThetaHardyLatticeDecoder ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaPrimeLaw
open ThetaResidualHaarGraph ThetaHardyInfiniteLatticeLaw

theorem oscillation (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d)
    {U : Set Series} (hU : IsOpen U) (hne : ∃ x,readings d x∈U)
    {V : Set ℝ} (hV : IsOpen V) (hVne : V.Nonempty) :
    0<haar {x | readings d x∈U ∧ decode d (readings d x)∈V} := by
  obtain ⟨F,hF,hx⟩ := ThetaHardyLatticeDecoder.represents hd
  let W := (readings d ⁻¹' U) ×ˢ V
  have ho : IsOpen W := (hU.preimage (continuous_readings hd)).prod hV
  obtain ⟨x,h⟩ := hne
  obtain ⟨y,hy⟩ := hVne
  have H := ThetaResidualHaarGraph.full_support hAP hF ho ⟨(x,y),h,hy⟩
  change 0<Measure.map (fun u : G => (u,F u)) haar W at H
  have hm : Measurable (fun u : G => (u,F u)) := measurable_id.prodMk (Lp.stronglyMeasurable F).measurable
  rw [Measure.map_apply hm ho.measurableSet] at H
  apply H.trans_le
  apply measure_mono_ae
  filter_upwards [hx] with u hu
  exact fun h => ⟨h.1,hu ▸ h.2⟩

theorem no_continuous_version (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d)
    {f : Series → ℝ} (hf : Continuous f) :
    ¬ ((fun x => f (readings d x))=ᵐ[haar](fun x => decode d (readings d x))) := by
  intro heq
  let z := readings d (1 : G)
  let U := f ⁻¹' Iio (f z+1)
  let V := Ioi (f z+1)
  have ho : IsOpen U := isOpen_Iio.preimage hf
  have hv : IsOpen V := isOpen_Ioi
  have hu : readings d 1∈U := by change f z<f z+1;linarith
  have v : f z+2∈V := by change f z+1<f z+2;linarith
  have h := oscillation hAP hd ho ⟨1,hu⟩ hv ⟨f z+2,v⟩
  have null : ∀ᵐ x ∂haar,¬ (readings d x∈U ∧ decode d (readings d x)∈V) := by
    filter_upwards [heq] with x hx
    rintro ⟨a,b⟩
    change f (readings d x)<f z+1 at a
    change f z+1<decode d (readings d x) at b
    linarith only [a,b,hx]
  exact h.ne' (by simpa only [ae_iff,not_not] using null)

#print axioms oscillation
#print axioms no_continuous_version
end Arxiv.«2501.03234».ThetaFixedHardyLatticeReconstruction
