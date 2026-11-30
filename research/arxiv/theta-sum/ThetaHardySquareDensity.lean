import ThetaHardyUnwrapDensity
import ThetaHardyCirclePlancherel

/-! A square-integrable Lebesgue density for every signed Hardy-power prime law. -/
noncomputable section
open MeasureTheory Real Filter Set
namespace Arxiv.«2501.03234».ThetaHardySquareDensity
open ThetaHardyLawFourierSamples ThetaHardyPowerPrimeLaw ThetaHardyPowerFunction ThetaProfiniteUnits
open ThetaHardyPowerTail ThetaSignedExtremeSpectrum ThetaHardyPowerReflection ThetaHardyWrappedLaw

theorem density {d : ℝ} (hd : 0<d) :
    ∃ k : ℝ → ℝ, MemLp k 2 volume ∧ law hd=volume.withDensity (fun x => ENNReal.ofReal (k x)) := by
  let B := 1+∑' z,weight z^(1+d)
  have b : 0<B := by
    have h : 0≤∑' z,weight z^(1+d) := tsum_nonneg (fun z => rpow_nonneg (weight_nonneg z) _)
    dsimp only [B];linarith
  have bound (x : G) : |mark d x|<B := by
    have h := (norm_tsum_le_tsum_norm (summable_term hd x).norm).trans
      ((summable_term hd x).norm.tsum_le_tsum (fun z => majorant d z x) (summable_weights hd))
    change ‖mark d x‖≤_ at h
    rw [Real.norm_eq_abs] at h
    dsimp only [B];linarith
  let T := 2*B
  let : Fact (0<T) := ⟨by dsimp only [T];linarith⟩
  have support : ∀ᵐ x ∂law hd,x∈Ioc (-B) (-B+T) := by
    change ∀ᵐ x ∂(haar.map (fun x => markL1 hd x)),_
    have rep : (fun x => markL1 hd x)=ᵐ[haar]mark d := (markIntegrable hd).coeFn_toL1
    rw [Measure.map_congr rep]
    apply ae_map_iff (continuous_mark hd).measurable.aemeasurable measurableSet_Ioc |>.mpr
    exact Eventually.of_forall (fun x => ⟨(abs_lt.mp (bound x)).1,by dsimp [T];linarith only [(abs_lt.mp (bound x)).2]⟩)
  obtain ⟨g,gm,g2,eq⟩ := ThetaHardyCirclePlancherel.density (wrapped hd T) (summable hd)
  exact ThetaHardyUnwrapDensity.unwrap (law hd) (-B) support gm g2 eq

theorem absolutelyContinuous {d : ℝ} (hd : 0<d) : law hd ≪ volume := by
  obtain ⟨k,_,eq⟩ := density hd
  rw [eq]
  exact withDensity_absolutelyContinuous _ _

#print axioms density
#print axioms absolutelyContinuous
end Arxiv.«2501.03234».ThetaHardySquareDensity
