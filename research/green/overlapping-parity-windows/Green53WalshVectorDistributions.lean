import Green53WalshScalarLaw
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Joint distributions of weighted binary parity sums -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset MeasureTheory ProbabilityTheory Green53WalshSyndromeCounts
open scoped Classical RealInnerProductSpace
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def vectorScore (A:Finset (V J)) (w:I → V J → ℝ) (x:V J) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 (fun i => sample A (w i) x)

noncomputable def vectorLaw (A:Finset (V J)) (w:I → V J → ℝ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  let μ := (PMF.uniformOfFintype (V J)).map (vectorScore A w)
  ⟨μ.toMeasure,inferInstance⟩

theorem projected_score (A:Finset (V J)) (w:I → V J → ℝ) (x:V J) (t:EuclideanSpace ℝ I) :
    inner ℝ (vectorScore A w x) t = sample A (fun r => ∑ i,t i*w i r) x := by
  rw [PiLp.inner_apply]
  change ∑ i,inner ℝ (sample A (w i) x) (t i)=_
  simp only [Real.inner_apply,sample,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  ring

theorem projected_character (A:Finset (V J)) (w:I → V J → ℝ) (t:EuclideanSpace ℝ I) :
    charFun (vectorLaw A w) t = cubeMean A (fun r => ∑ i,t i*w i r) := by
  classical
  let μ := PMF.uniformOfFintype (V J)
  let f := vectorScore A w
  let g := sample A (fun r => ∑ i,t i*w i r)
  have eq : charFun (vectorLaw A w) t=charFun (law A (fun r => ∑ i,t i*w i r)) (1:ℝ) := by
    change charFun (μ.map f).toMeasure t = charFun (μ.map g).toMeasure (1:ℝ)
    have fm : Measurable f := measurable_of_countable _
    have gm : Measurable g := measurable_of_countable _
    rw [←PMF.toMeasure_map f μ fm,←PMF.toMeasure_map g μ gm,charFun_apply,charFun_apply_real,
      integral_map fm.aemeasurable (by fun_prop),integral_map gm.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards with x
    simp [f,g,projected_score]
  simpa [law_characteristic] using eq
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.vectorScore
#print axioms Green53CorrelatedReadings.vectorLaw
#print axioms Green53CorrelatedReadings.projected_score
#print axioms Green53CorrelatedReadings.projected_character
