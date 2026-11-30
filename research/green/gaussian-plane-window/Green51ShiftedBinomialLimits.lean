import Green51TriangularBinomialCLT
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Moving thresholds in rare binomial counts -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped ProbabilityTheory Topology

noncomputable def shiftedNormal (x : ℝ) : ProbabilityMeasure ℝ := ⟨gaussianReal x 1,inferInstance⟩
noncomputable def normalCDF (x : ℝ) := (gaussianReal 0 1).real (Iio x)

theorem shift_transform (m : ℕ) (p : Icc (0:ℝ) 1) (a c s t : ℝ) :
    charFun (normalized m p c s : Measure ℝ) t =
      charFun (normalized m p a s : Measure ℝ) t * cexp ((((a-c)/s*t:ℝ):ℂ)*I) := by
  rw [transform,transform]
  set u : ℂ := (1+((p:ℝ):ℂ)*(cexp (((t/s:ℝ):ℂ)*I)-1))^m
  rw [mul_right_comm _ u,← Complex.exp_add]
  congr 2
  push_cast;ring

theorem shifted_limit (m : ℕ → ℕ) (q : ℕ → Icc (0:ℝ) 1) (s c : ℕ → ℝ) {a : ℝ}
    (grow : Tendsto s atTop atTop) (sq : ∀ᶠ n : ℕ in atTop,(s n)^2=(m n:ℝ)*(q n:ℝ))
    (small : ∀ᶠ n : ℕ in atTop,(q n:ℝ)≤1/2)
    (error : Tendsto (fun n => (m n:ℝ)*(q n:ℝ)^2) atTop (𝓝 0))
    (shift : Tendsto (fun n => ((s n)^2-c n)/s n) atTop (𝓝 a)) :
    Tendsto (fun n => normalized (m n) (q n) (c n) (s n)) atTop (𝓝 (shiftedNormal a)) := by
  have weak := rare_binomial_limit m q s grow sq small error
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  have base := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp weak t
  have cast := Complex.continuous_ofReal.continuousAt.tendsto.comp (shift.mul_const t)
  have fac := Complex.continuous_exp.continuousAt.tendsto.comp (cast.mul_const I)
  have lim := base.mul fac
  have id : charFun (normalLaw : Measure ℝ) t * cexp (((a*t:ℝ):ℂ)*I)=charFun (shiftedNormal a : Measure ℝ) t := by
    rw [show (normalLaw:Measure ℝ)=gaussianReal 0 1 from rfl,show (shiftedNormal a:Measure ℝ)=gaussianReal a 1 from rfl,
      charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_add]
    congr 1; push_cast; ring
  rw [← id]
  apply lim.congr'
  exact Filter.Eventually.of_forall fun n => (shift_transform (m n) (q n) ((s n)^2) (c n) (s n) t).symm

theorem cutoff_limit {μ : ℕ → ProbabilityMeasure ℝ} {a : ℝ} (h : Tendsto μ atTop (𝓝 (shiftedNormal a))) :
    Tendsto (fun n => (μ n : Measure ℝ).real (Iio 0)) atTop (𝓝 (normalCDF (-a))) := by
  letI : NullSingletonClass (gaussianReal a 1) := nullSingletonClass_gaussianReal one_ne_zero
  have null : (shiftedNormal a : Measure ℝ) (frontier (Iio (0:ℝ)))=0 := by
    rw [frontier_Iio]
    change gaussianReal a 1 _=0
    exact measure_singleton _
  have lim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h null
  have realLim := (ENNReal.tendsto_toReal (measure_ne_top (shiftedNormal a : Measure ℝ) (Iio 0))).comp lim
  have id : (shiftedNormal a : Measure ℝ).real (Iio 0)=normalCDF (-a) := by
    unfold normalCDF Measure.real
    change (gaussianReal a 1 _).toReal=_
    rw [show gaussianReal a 1=(gaussianReal 0 1).map (fun r => r+a) by simp [gaussianReal_map_add_const]]
    rw [Measure.map_apply (by fun_prop) measurableSet_Iio]
    congr 2
    ext x
    simp only [mem_preimage,mem_Iio]
    constructor <;> intro h <;> linarith
  rw [← id]
  exact realLim

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.shift_transform
#print axioms Green51GaussianPlaneWindow.shifted_limit
#print axioms Green51GaussianPlaneWindow.cutoff_limit
