import ThetaJointPrimeExcursions

/-! Joint weak limits and exact support for the canonical theta residual and finitely many signed row moments. -/
noncomputable section
open Filter Topology MeasureTheory Set
namespace Arxiv.«2501.03234».ThetaJointHardyCanonicalSupport
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaJointHardyFrequencies ThetaJointHardyMomentLaw ThetaJointHardyBoxes ThetaFiniteHardyObservables
open ThetaHardyPowerFunction ThetaContinuousPrimeObservables

theorem graph (hAP : ProgressionMangoldt) :
    ∃ F : G →₁[haar] ℝ, Represents residual F ∧
      Tendsto ThetaLiftedPrimeMeasures.joint atTop (𝓝 (ThetaResidualHaarGraph.graph F)) ∧
      ∀ W : Set (G×ℝ), IsOpen W → W.Nonempty → 0<(ThetaResidualHaarGraph.graph F : Measure (G×ℝ)) W := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP ThetaPrimeLaw.residual_approximable
  exact ⟨F,hF,ThetaPrimeResidualGraphLaw.original hAP hF,fun _ => ThetaResidualHaarGraph.full_support hAP hF⟩

theorem boxes (hAP : ProgressionMangoldt) {k q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {D : Fin k → ℝ} (hD : ∀ i,0<D i) :
    ∃ ν : ProbabilityMeasure (Space k), Tendsto (ThetaLiftedPrimeMeasures.empirical (values q D)) atTop (𝓝 ν) ∧
      (ν : Measure (Space k)).support=range (model q D) ×ˢ univ ∧
      ∀ (I : Fin k → Set ℝ) (J : Set ℝ), (∀ i,IsOpen (I i)) → IsOpen J →
        (∀ i,(frontier (I i)).Countable) → (frontier J).Countable →
        Tendsto (fraction q r D I J) atTop (𝓝 ((q.totient:ℝ)*(ν : Measure (Space k)).real (box r I J))) ∧
        (0<(q.totient:ℝ)*(ν : Measure (Space k)).real (box r I J) ↔
          J.Nonempty ∧ ∃ x : G,code q x=r ∧ ∀ i,mark (D i) x∈I i) := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP ThetaPrimeLaw.residual_approximable
  have L := ThetaJointHardyMomentLaw.limit hAP hF hq hD
  refine ⟨distribution q hD F,L.1,L.2,?_⟩
  intro I J oI oJ cI cJ
  exact ⟨ThetaJointHardyFrequencies.limit hAP hF hq hr hu hD (fun i => (oI i).measurableSet) oJ.measurableSet cI cJ,
    ThetaJointHardyFrequencies.positive_iff hAP hF hq hD oI oJ⟩

#print axioms graph
#print axioms boxes
end Arxiv.«2501.03234».ThetaJointHardyCanonicalSupport
