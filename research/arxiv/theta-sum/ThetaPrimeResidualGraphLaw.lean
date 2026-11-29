import ThetaLiftedPrimeMeasures
import ThetaUnitRealRectangles
import ThetaResidualClassTestMass
import ThetaResidualHaarGraph

/-! The original residual paired with the profinite residue of each prime converges to its full-support graph law. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrimeResidualGraphLaw
open ThetaLiftedPrimeMeasures ThetaResidualHaarGraph ThetaUnitRealRectangles ThetaProfiniteUnits
open ThetaPrimeUnitNeighborhoods ThetaPrimeUnitLifts ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaPrimeLaw
open ThetaConditionalHaar ThetaShortConditionalLaw ThetaResidualClassTestMass

lemma rectangle_limit (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (n : ℕ) (x : G) {E : Set ℝ} (hm : MeasurableSet E) (hc : (frontier E).Countable) :
    Tendsto (fun X => (joint X : Measure (G×ℝ)).real (cell n x ×ˢ E)) atTop
      (𝓝 ((graph F : Measure (G×ℝ)).real (cell n x ×ˢ E))) := by
  classical
  let C := cell n x ×ˢ E
  let f (p : ℕ) := C.indicator (fun _ => (1:ℝ)) (sample p)
  have he : ∀ᶠ p : ℕ in atTop,p.Prime → f p=test n.factorial (address x n) E p := by
    filter_upwards [eventually_gt_atTop n] with p hn hp
    have h : point p∈cell n x ↔ p%n.factorial=address x n := by
      change address (point p) n=_ ↔ _
      rw [fixed hp hn]
    simp only [f,C,sample,indicator_apply,mem_prod,test,h]
  have hq := Nat.factorial_pos n
  have hpos := positive hAP hq (below x n) (coprime x n)
  have t := replace_mean (ThetaResidualClassTestMass.limit hAP hq (below x n) (coprime x n) hF hm hc) he
  have cell_fibre : cell n x=fibre n.factorial (address x n) := (cell_eq x n).symm
  have e := rectangle F hpos hm
  rw [← cell_fibre] at e t
  rw [e]
  apply t.congr'
  filter_upwards [eventually_ge_atTop 2] with X hX
  exact (event hX sample ((cell_open n x).measurableSet.prod hm)).symm

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    Tendsto joint atTop (𝓝 (graph F)) := by
  let (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos _).ne'⟩
  let (n : ℕ) : SecondCountableTopology (U n) := Finite.toSecondCountableTopology
  let : SecondCountableTopology G := TopologicalSpace.secondCountableTopology_induced G ((n : ℕ) → U n) Subtype.val
  apply pi_system.tendsto_probabilityMeasure_of_tendsto_of_mem
    (fun _ => ThetaUnitRealRectangles.measurable) (fun _ h _ hx => ThetaUnitRealRectangles.basis h hx)
  intro W hW
  obtain ⟨n,x,E,hm,hc,rfl⟩ := hW
  exact NNReal.tendsto_coe.mp (rectangle_limit hAP hF n x hm hc)

#print axioms rectangle_limit
#print axioms original
end Arxiv.«2501.03234».ThetaPrimeResidualGraphLaw
