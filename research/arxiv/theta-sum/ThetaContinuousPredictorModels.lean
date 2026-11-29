import ThetaUniformUnitCylinders
import ThetaPrimeUnitLifts
import ThetaHardyEndpointPaired

/-! A continuous predictor sampled at the prime lifts represents the same random variable on Haar space. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaContinuousPredictorModels
open ThetaProfiniteUnits ThetaPrimeUnitNeighborhoods ThetaPrimeUnitLifts ThetaPrimeLaw
open ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaPeriodMeans

def close (f : ℕ → ℝ) (g : G → ℝ) :=
  ∀ ε : ℝ,0<ε → ∀ᶠ p : ℕ in atTop,p.Prime → |f p-g (point p)|<ε

theorem represents {f : ℕ → ℝ} {g : G → ℝ} (hg : Continuous g) (hc : close f g) :
    ∃ Y : G →₁[haar] ℝ,Represents f Y ∧ (fun x => Y x)=ᵐ[haar]g := by
  have I := hg.integrable_of_hasCompactSupport (μ:=haar) (HasCompactSupport.of_compactSpace _)
  let Y := I.toL1 g
  refine ⟨Y,?_,I.coeFn_toL1⟩
  intro ε he
  have h : 0<ε/4 := by positivity
  obtain ⟨T,v,per,V⟩ := ThetaUniformUnitCylinders.approximate hg h
  refine ⟨T,v,per,?_,?_⟩
  · apply (ThetaHardyPowerPrimeLaw.mean_control (f:=fun p => |f p-v p|) (half_pos he) ?_).mono
    · intro X hx;linarith only [hx]
    · filter_upwards [hc _ h,eventually_gt_atTop T] with p a hT hp
      have e : cylinder T v (point p)=v p := by change v (address (point p) T)=v p;rw [fixed hp hT,per]
      have b := V (point p)
      rw [e] at b
      linarith only [a hp,b,abs_sub_le (f p) (g (point p)) (v p)]
  · have B : ∀ᵐ x ∂haar,|Y x-cylinder T v x|≤ε := by
      filter_upwards [I.coeFn_toL1] with x hx
      change Y x=g x at hx
      rw [hx]
      linarith only [V x,he]
    simpa using integral_mono_of_nonneg (ae_of_all haar fun x => abs_nonneg (Y x-cylinder T v x)) (integrable_const ε) B

theorem difference {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {f : ℕ → ℝ} {g : G → ℝ} (hg : Continuous g) (hc : close f g) :
    ∃ H : G →₁[haar] ℝ,Represents (fun p => residual p-f p) H ∧
      (fun x => H x)=ᵐ[haar]fun x => F x-g x := by
  obtain ⟨Y,hY,eY⟩ := represents hg hc
  have E := Lp.coeFn_sub F Y
  refine ⟨F-Y,?_,?_⟩
  · simpa only [sub_zero] using ThetaHardyEndpointPaired.subtract hF hY 0
      (D:=F-Y) (E.mono (fun x hx => by simpa only [Pi.sub_apply,sub_zero] using hx))
  · filter_upwards [E,eY] with x hx hy
    simpa only [Pi.sub_apply,hy] using hx

#print axioms represents
#print axioms difference
end Arxiv.«2501.03234».ThetaContinuousPredictorModels
