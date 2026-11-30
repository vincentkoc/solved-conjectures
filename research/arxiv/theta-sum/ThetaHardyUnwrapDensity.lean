import ThetaHardyWrappedLaw
import ThetaHardyDensityFromTests
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Lifting a square-integrable density through an interval supporting a finite real measure. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped BoundedContinuousFunction
namespace Arxiv.«2501.03234».ThetaHardyUnwrapDensity
open ThetaHardyWrappedLaw ThetaHardyDensityFromTests
variable {T : ℝ} [Fact (0<T)]

theorem unwrap (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ)
    (support : ∀ᵐ x ∂μ,x∈Ioc a (a+T)) {g : AddCircle T → ℝ}
    (gm : Measurable g) (g2 : MemLp g 2 AddCircle.haarAddCircle)
    (wrapped : μ.map (project T)=AddCircle.haarAddCircle.withDensity (fun x => ENNReal.ofReal (g x))) :
    ∃ k : ℝ → ℝ, MemLp k 2 volume ∧ μ=volume.withDensity (fun x => ENNReal.ofReal (k x)) := by
  let U := Ioc a (a+T)
  let proj := project T
  let lift (x : AddCircle T) : ℝ := (AddCircle.equivIoc T a x).val
  have lm : Measurable lift := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc T a).measurable
  have pm : Measurable proj := AddCircle.measurable_mk'
  have pmv : MeasurePreserving proj (volume.restrict U) volume := AddCircle.measurePreserving_mk T a
  have back {x : ℝ} (h : x∈U) : lift (proj x)=x := congrArg Subtype.val (AddCircle.equivIoc_coe_eq h)
  let w (x : AddCircle T) := max (g x) 0
  let κ (x : ℝ) := T⁻¹*w (proj x)
  let k := U.indicator κ
  have wm : Measurable w := gm.max measurable_const
  have w2 : MemLp w 2 AddCircle.haarAddCircle := g2.mono wm.aestronglyMeasurable (Eventually.of_forall
    (fun x => by dsimp only [w];rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)];exact max_le (le_abs_self _) (abs_nonneg _)))
  have wv : MemLp w 2 volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact w2.smul_measure (by finiteness)
  have κ2 : MemLp κ 2 (volume.restrict U) := (wv.comp_measurePreserving pmv).const_mul _
  have km : Measurable k := (measurable_const.mul (wm.comp pm)).indicator measurableSet_Ioc
  let : IsFiniteMeasure (volume.restrict U) := ⟨by simp [U]⟩
  have ki : Integrable k volume := (integrable_indicator_iff measurableSet_Ioc).mpr (κ2.integrable (by norm_num))
  refine ⟨k,(memLp_indicator_iff_restrict measurableSet_Ioc).mpr κ2,recover μ volume km ki ?_⟩
  intro f
  have e : (∫ x,f x ∂μ)=∫ x,f (lift x) ∂μ.map proj := by
    rw [integral_map (μ:=μ) (f:=fun x => f (lift x)) pm.aemeasurable (f.continuous.measurable.comp lm).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [support] with x hx
    rw [back hx]
  rw [e,wrapped,integral_withDensity_eq_integral_toReal_smul (μ:=AddCircle.haarAddCircle) gm.ennreal_ofReal
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (fun x => f (lift x))]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]
  rw [AddCircle.integral_haarAddCircle,←AddCircle.integral_preimage T a]
  change T⁻¹*(∫ x in U,w (proj x)*f (lift (proj x)))=∫ x,k x*f x
  rw [←integral_const_mul]
  have eq (x : ℝ) : k x*f x=U.indicator (fun y => κ y*f y) x := by
    by_cases h : x∈U <;> simp [k,h]
  simp only [eq]
  rw [integral_indicator (s:=U) (show MeasurableSet U from measurableSet_Ioc)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  change T⁻¹*(w (proj x)*f (lift (proj x)))=κ x*f x
  rw [back hx]
  unfold κ
  ring

#print axioms unwrap
end Arxiv.«2501.03234».ThetaHardyUnwrapDensity
