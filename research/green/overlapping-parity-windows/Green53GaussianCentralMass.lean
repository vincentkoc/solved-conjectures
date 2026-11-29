import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Positive mass about zero for centred multivariate Gaussians -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open MeasureTheory Matrix ProbabilityTheory
open scoped MatrixOrder
variable {I : Type*} [Fintype I]

theorem standard_positive (U : Set (EuclideanSpace ℝ I)) (op : IsOpen U) (contains : (0:EuclideanSpace ℝ I)∈U) :
    0<stdGaussian (EuclideanSpace ℝ I) U := by
  letI : (gaussianReal 0 1).IsOpenPosMeasure := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have cont := PiLp.continuous_toLp 2 (fun _ : I => ℝ)
  rw [←map_pi_eq_stdGaussian,Measure.map_apply cont.measurable op.measurableSet]
  exact (op.preimage cont).measure_pos _ ⟨0,contains⟩

theorem central_positive [DecidableEq I] (S : Matrix I I ℝ) (U : Set (EuclideanSpace ℝ I))
    (op : IsOpen U) (contains : (0:EuclideanSpace ℝ I)∈U) :
    0<multivariateGaussian 0 S U := by
  let f : EuclideanSpace ℝ I → EuclideanSpace ℝ I := fun x =>
    (0:EuclideanSpace ℝ I)+toEuclideanCLM (𝕜:=ℝ) (CFC.sqrt S) x
  have cont : Continuous f := by dsimp [f]; fun_prop
  change 0<(stdGaussian (EuclideanSpace ℝ I)).map f U
  rw [Measure.map_apply cont.measurable op.measurableSet]
  apply standard_positive _ (op.preimage cont)
  simpa [f] using contains
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.standard_positive
#print axioms Green53CorrelatedReadings.central_positive
