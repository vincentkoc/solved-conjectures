import ThetaHaarUnitLevel
import ThetaConductorPredictionError

/-! Transfer of the optimal periodic quadratic error to the Haar representative. -/
namespace Arxiv.«2501.03234».ThetaHaarOptimalPeriodError
open Filter Topology MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPeriodMeans ThetaDisjointPrimeCofactors ThetaDiagonalConstant
noncomputable section

theorem period (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (m : ℕ) (hm : 0 < m) : ∃ g : ℕ → ℝ,OnMod m g ∧
    Integrable (fun x => (F x-cylinder m g x)^2) haar ∧
    (∫ x,(F x-cylinder m g x)^2 ∂haar) ≤ missing m := by
  obtain ⟨g,hg,h⟩ := (ThetaConductorPredictionError.projection hAP m hm).1
  have hg' := ThetaPeriodMeans.onMod_lift (Nat.dvd_factorial hm le_rfl) hg
  obtain ⟨Y,hY,e⟩ := ThetaHaarCylinderDifference.represents hF m hg'
  have hn : 0 ≤ missing m := tsum_nonneg (lost_nonneg m)
  have ⟨I,B⟩ := ThetaHaarSecondMomentTransfer.cost hAP hY (φ:=fun x : ℝ => x^2)
    (by fun_prop) (fun _ => sq_nonneg _) hn h
  have eq : (fun x => (Y x)^2)=ᵐ[haar](fun x => (F x-cylinder m g x)^2) :=
    e.mono (fun x hx => congrArg (fun t : ℝ => t^2) hx)
  exact ⟨g,hg,(integrable_congr eq).mp I,(integral_congr_ae eq).symm.trans_le B⟩

#print axioms period
end
end Arxiv.«2501.03234».ThetaHaarOptimalPeriodError
