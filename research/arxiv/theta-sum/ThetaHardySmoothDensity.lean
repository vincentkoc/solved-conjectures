import ThetaHardyDensityInversion
import ThetaHardyDensitySpectrum
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The real inverse transform is a nonnegative smooth density with the same compact support bound. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Set Filter FourierTransform
open scoped FourierTransform ContDiff
namespace Arxiv.«2501.03234».ThetaHardySmoothDensity
open ThetaHardyDensitySpectrum

theorem density (μ : Measure ℝ) [IsFiniteMeasure μ] (hac : μ≪volume) {K : Set ℝ} (hcK : IsCompact K)
    (support : μ Kᶜ=0) {a c : ℝ} (ha : 0<a) (hc : 0<c)
    (H : ∀ᶠ t : ℝ in atTop, ‖charFun μ t‖≤exp (-c*(t^a/log t))) :
    ∃ k : ℝ → ℝ,ContDiff ℝ ∞ k ∧ (∀ x,0≤k x) ∧ HasCompactSupport k ∧
      μ=volume.withDensity (fun x => ENNReal.ofReal (k x)) := by
  obtain ⟨hi,C⟩ := smooth μ hac ha hc H
  let y := 𝓕⁻ (𝓕 (initial μ))
  let k (x : ℝ) := (y x).re
  have diff : ContDiff ℝ ∞ k := Complex.reCLM.contDiff.comp C
  have h := ThetaHardyDensityInversion.invert (integrable μ hac) hi
  have ae : ∀ᵐ x ∂volume,k x=(μ.rnDeriv volume x).toReal := by
    filter_upwards [h] with x hx
    exact (congrArg Complex.re hx).symm
  have pos : ∀ x,0≤k x := by
    have same : (fun x => max 0 (k x))=ᵐ[volume]k := by
      filter_upwards [ae] with x hx using max_eq_right (hx ▸ ENNReal.toReal_nonneg)
    have eq := eq_of_ae_eq same (continuous_const.max diff.continuous) diff.continuous
    intro x
    exact (le_max_left ..).trans_eq (congrFun eq x)
  have eq : μ=volume.withDensity (fun x => ENNReal.ofReal (k x)) := by
    rw [←Measure.withDensity_rnDeriv_eq μ volume hac]
    apply withDensity_congr_ae
    filter_upwards [ae,μ.rnDeriv_lt_top volume] with x hx ht
    rw [hx,ENNReal.ofReal_toReal ht.ne]
  refine ⟨k,diff,pos,?_,eq⟩
  apply HasCompactSupport.intro' hcK hcK.isClosed
  rw [eq,withDensity_apply_eq_zero diff.continuous.measurable.ennreal_ofReal] at support
  let U := {x | 0<k x} ∩ Kᶜ
  have uo : IsOpen U := (isOpen_lt continuous_const diff.continuous).inter hcK.isClosed.isOpen_compl
  have uz : volume U=0 := by simpa only [U,ne_eq,ENNReal.ofReal_eq_zero,not_le] using support
  have empty := uo.eq_empty_of_measure_zero uz
  intro x hx
  by_contra ne
  have mem : x∈U := ⟨lt_of_le_of_ne (pos x) (Ne.symm ne),hx⟩
  simpa [empty] using mem

#print axioms density
end Arxiv.«2501.03234».ThetaHardySmoothDensity
