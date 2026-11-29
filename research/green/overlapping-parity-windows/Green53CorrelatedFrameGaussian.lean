import Green53WalshVectorDistributions
import Green53WalshCovarianceLimits

/-! # Gaussian limits for overlapping parity readings with a convergent covariance -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53WalshSyndromeCounts
open scoped Classical
variable {I : Type*} [Fintype I] [DecidableEq I] {J : ℕ → Type*} [∀ n,Fintype (J n)]

theorem vector_gaussian (A : (n:ℕ) → Finset (V (J n))) (w : (n:ℕ) → I → V (J n) → ℝ)
    (D : ℕ → ℕ) (h : ℕ → ℝ) {K C : ℝ} (cn : 0≤C)
    (growth : Tendsto h atTop atTop) (sparse : Tendsto (fun n => (D n:ℝ)/h n) atTop (𝓝 0))
    (size : ∀ᶠ n in atTop, ((A n).card:ℝ)≤K*(h n)^2)
    (width : ∀ᶠ n in atTop, ∀ i,∀ r∈A n, |w n i r|≤C/h n)
    (structure_ok : ∀ᶠ n in atTop, 0∉A n ∧ ∀ j,(active (A n) j).card≤D n)
    (S : Matrix I I ℝ) (entries : ∀ i j,Tendsto (fun n => gram_entry (A n) (w n) i j) atTop (𝓝 (S i j))) :
    Tendsto (fun n => vectorLaw (A n) (w n)) atTop
      (𝓝 (⟨multivariateGaussian 0 S,inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I))) := by
  let M := fun n => gram_entry (A n) (w n)
  have ps := limiting_positive M S entries (fun n => gram_positive (A n) (w n))
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let z (n:ℕ) (r:V (J n)) := ∑ i,t i*w n i r
  have wid : ∀ᶠ n in atTop,∀ r∈A n, |z n r|≤((∑ i,|t i|)*C)/h n := by
    filter_upwards [width] with n wn r hr
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i,|t i| *(C/h n) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (wn i r hr) (abs_nonneg _)
      _ = _ := by rw [←sum_mul]; ring
  have small := normalized_characteristics A z D h (mul_nonneg (sum_nonneg fun i _ => abs_nonneg (t i)) cn)
    growth sparse size wid structure_ok
  have vl : Tendsto (fun n => ∑ r∈A n,-(z n r)^2/2) atTop (𝓝 (-(t ⬝ᵥ (S *ᵥ t))/2)) := by
    simpa only [M,gram_quadratic,z,←sum_div,sum_neg_distrib] using
      (quadratic_tendsto M S entries (fun i => t i)).neg.div_const 2
  have last := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp vl)
  have rem : Tendsto (fun n => cubeMean (A n) (z n)-(Real.exp (∑ r∈A n,-(z n r)^2/2):ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr small
  have result : Tendsto (fun n => cubeMean (A n) (z n)) atTop (𝓝 (Real.exp (-(t ⬝ᵥ (S *ᵥ t))/2):ℂ)) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using rem.add last
  simp_rw [projected_character]
  change Tendsto _ _ (𝓝 (charFun (multivariateGaussian 0 S) t))
  rw [charFun_multivariateGaussian ps]
  convert result using 2 <;> push_cast <;> simp <;> congr 1 <;> ring
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.vector_gaussian
