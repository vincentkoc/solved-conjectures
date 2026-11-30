import ThetaHardySmoothPrimeLaws
import ThetaHardyDensityIntervals
import ThetaHardyLebesguePrimeLaws

/-! Linear upper concentration on every set and a linear lower bound on one interval in each fixed class. -/
noncomputable section
open MeasureTheory Set Filter Real ProbabilityTheory
open scoped Topology
namespace Arxiv.«2501.03234».ThetaHardyPrimeIntervalComparison
open ThetaHardySmoothPrimeLaws ThetaNaturalPrimeMeans ThetaHardyDegreeFrequencies
open ThetaPrimeLaw ThetaDyadicLaw ThetaSignedHardyPower

theorem classes (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) {q r : ℕ}
    (hq : 0<q) (hr : r<q) (hu : r.Coprime q) :
    ∃ (ν : ProbabilityMeasure ℝ) (C η u v : ℝ),SmoothDensity ν.toMeasure ∧
      Tendsto (progressionLaw q r (fun p => moment p d)) atTop (𝓝 ν) ∧
      0<C ∧ 0<η ∧ u<v ∧ ∀ E : Set ℝ,MeasurableSet E →
        ν.toMeasure E≤ENNReal.ofReal C*volume E ∧ (E⊆Ioo u v → ENNReal.ofReal η*volume E≤ν.toMeasure E) ∧
        (volume (frontier E)=0 → Tendsto (frequency q r d E) atTop (𝓝 (ν.toMeasure.real E))) := by
  obtain ⟨ν,sm,weak⟩ := ThetaHardySmoothPrimeLaws.classes hAP hd hq hr hu
  obtain ⟨ν',_,_,_,w',freq⟩ := ThetaHardyLebesguePrimeLaws.classes hAP hd hq hr hu
  have eq : ν'=ν := tendsto_nhds_unique w' weak
  subst ν'
  obtain ⟨k,smooth,pos,compact,density⟩ := sm
  obtain ⟨C,η,u,v,Cp,ηp,uv,B⟩ := ThetaHardyDensityIntervals.compare ν.toMeasure k smooth.continuous pos compact density
  refine ⟨ν,C,η,u,v,⟨k,smooth,pos,compact,density⟩,weak,Cp,ηp,uv,?_⟩
  intro E me
  exact ⟨(B E me).1,(B E me).2,freq E me⟩

#print axioms classes
end Arxiv.«2501.03234».ThetaHardyPrimeIntervalComparison
