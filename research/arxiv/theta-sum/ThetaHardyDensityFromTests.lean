import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-! Recover a nonnegative finite measure from a real integrable density on continuous tests. -/
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction
namespace Arxiv.«2501.03234».ThetaHardyDensityFromTests

theorem recover {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [HasOuterApproxClosed X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] {k : X → ℝ} (km : Measurable k) (hk : Integrable k ν)
    (tests : ∀ f : X →ᵇ ℝ, (∫ x,f x ∂μ)=∫ x,k x*f x ∂ν) :
    μ=ν.withDensity (fun x => ENNReal.ofReal (k x)) := by
  let positive := ν.withDensity (fun x => ENNReal.ofReal (k x))
  let negative := ν.withDensity (fun x => ENNReal.ofReal (-k x))
  let : IsFiniteMeasure positive := isFiniteMeasure_withDensity_ofReal hk.2
  let : IsFiniteMeasure negative := isFiniteMeasure_withDensity_ofReal hk.neg.2
  have E : μ+negative=positive := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_add_measure (f.integrable (μ:=μ)) (f.integrable (μ:=negative)),tests]
    change _+(∫ x,f x ∂ν.withDensity (fun x => ENNReal.ofReal (-k x)))=
      ∫ x,f x ∂ν.withDensity (fun x => ENNReal.ofReal (k x))
    rw [integral_withDensity_eq_integral_toReal_smul (μ:=ν) (f:=fun x => ENNReal.ofReal (-k x)) (by fun_prop) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,
      integral_withDensity_eq_integral_toReal_smul (μ:=ν) (f:=fun x => ENNReal.ofReal (k x)) km.ennreal_ofReal (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
    simp only [ENNReal.toReal_ofReal',smul_eq_mul]
    have J : Integrable (fun x => max (-k x) 0) ν := hk.neg.pos_part
    rw [←integral_add (hk.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm))
      (J.mul_bdd f.continuous.aestronglyMeasurable (Eventually.of_forall f.norm_coe_le_norm))]
    apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
    by_cases h : 0≤k x
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    · have hn := le_of_not_ge h
      simp [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]
  let bad := {x | k x<0}
  have bm : MeasurableSet bad := measurableSet_lt km measurable_const
  have z : positive bad=0 := by
    rw [show positive bad=(∫⁻ x in bad,ENNReal.ofReal (k x) ∂ν) from withDensity_apply _ bm]
    apply setLIntegral_congr_fun bm (fun x hx => ENNReal.ofReal_eq_zero.mpr (le_of_lt hx)) |>.trans
    simp
  have nz : negative bad=0 := by
    have e := congrArg (fun m : Measure X => m bad) E
    change (μ+negative) bad=positive bad at e
    rw [Measure.add_apply,z,add_eq_zero] at e
    exact e.2
  have co : negative badᶜ=0 := by
    rw [show negative badᶜ=(∫⁻ x in badᶜ,ENNReal.ofReal (-k x) ∂ν) from withDensity_apply _ bm.compl]
    apply setLIntegral_congr_fun bm.compl (fun x hx => ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (le_of_not_gt hx))) |>.trans
    simp
  have zero : negative=0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [←measure_add_measure_compl bm,nz,co,add_zero]
  simpa only [zero,add_zero] using E

#print axioms recover
end Arxiv.«2501.03234».ThetaHardyDensityFromTests
