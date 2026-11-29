import Green53DualCharacteristicLimits
import Green53CorrelatedFrameGaussian

/-! # A joint Gaussian limit from vanishing normalized widths and growing dual distance -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology MeasureTheory ProbabilityTheory Matrix Green53WalshSyndromeCounts Green53CorrelatedReadings
open scoped Classical
variable {I:Type*} [Fintype I] [DecidableEq I] {J:ℕ→Type*} [∀ n,Fintype (J n)]

theorem variance_limit (A:(n:ℕ)→Finset (V (J n))) (z:(n:ℕ)→V (J n)→ℝ)
    (w:ℕ→ℝ) (ind:∀ d,∀ᶠ n in atTop,ShortIndependent (fun r:A n=>r.val) d)
    (lim:Tendsto w atTop (𝓝 0)) (width:∀ᶠ n in atTop,∀ r∈A n,|z n r|≤w n)
    (v:ℝ) (energy:Tendsto (fun n=>∑ r∈A n,(z n r)^2) atTop (𝓝 v)) :
    Tendsto (fun n=>cubeMean (A n) (z n)) atTop (𝓝 (Real.exp (-v/2):ℂ)) := by
  have top := energy.eventually_le_const (lt_add_one v)
  have small : ∀ᶠ n in atTop,∀ r∈A n,|z n r|≤1/2 := by
    filter_upwards [width,lim.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n hn wn r hr
    exact (hn r hr).trans wn
  have fourth : Tendsto (fun n=>∑ r∈A n,|z n r|^4) atTop (𝓝 0) := by
    apply squeeze_zero' (g:=fun n=>(w n)^2*(∑ r∈A n,(z n r)^2))
    · exact Filter.Eventually.of_forall fun n=>sum_nonneg fun _ _=>by positivity
    · filter_upwards [width] with n hn
      rw [mul_sum]
      apply sum_le_sum
      intro r hr
      rw [show |z n r|^4=|z n r|^2*(z n r)^2 by rw [show |z n r|^4=(|z n r|^2)^2 by ring,sq_abs]; ring]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hn r hr) 2) (sq_nonneg _)
    · simpa using (lim.pow 2).mul energy
  have err := cube_limit A z (v+1) ind small top fourth
  have diff := tendsto_zero_iff_norm_tendsto_zero.mpr err
  have vl : Tendsto (fun n=>∑ r∈A n,-(z n r)^2/2) atTop (𝓝 (-v/2)) := by
    simpa only [←sum_div,sum_neg_distrib] using energy.neg.div_const 2
  have base := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp vl)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using diff.add base

theorem vector_limit (A:(n:ℕ)→Finset (V (J n))) (w:(n:ℕ)→I→V (J n)→ℝ)
    (u:ℕ→ℝ) (sn:Tendsto u atTop (𝓝 0)) (width:∀ᶠ n in atTop,∀ i,∀ r∈A n,|w n i r|≤u n)
    (ind:∀ d,∀ᶠ n in atTop,ShortIndependent (fun r:A n=>r.val) d)
    (S:Matrix I I ℝ) (entries:∀ i j,Tendsto (fun n=>gram_entry (A n) (w n) i j) atTop (𝓝 (S i j))) :
    Tendsto (fun n=>vectorLaw (A n) (w n)) atTop
      (𝓝 (⟨multivariateGaussian 0 S,inferInstance⟩:ProbabilityMeasure (EuclideanSpace ℝ I))) := by
  let M := fun n=>gram_entry (A n) (w n)
  have ps := limiting_positive M S entries (fun n=>gram_positive (A n) (w n))
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let z (n:ℕ) (r:V (J n)) := ∑ i,t i*w n i r
  have wid : ∀ᶠ n in atTop,∀ r∈A n,|z n r|≤(∑ i,|t i|)*u n := by
    filter_upwards [width] with n hn r hr
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    exact sum_le_sum fun i _=>by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hn i r hr) (abs_nonneg _)
  have ve : Tendsto (fun n=>∑ r∈A n,(z n r)^2) atTop (𝓝 (t ⬝ᵥ (S *ᵥ t))) := by
    simpa only [M,gram_quadratic,z] using quadratic_tendsto M S entries (fun i=>t i)
  have result := variance_limit A z _ ind (by simpa using sn.const_mul (∑ i,|t i|)) wid _ ve
  simp_rw [projected_character]
  change Tendsto _ _ (𝓝 (charFun (multivariateGaussian 0 S) t))
  rw [charFun_multivariateGaussian ps]
  convert result using 2 <;> push_cast <;> simp <;> congr 1 <;> ring

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.variance_limit
#print axioms Green53DualDistancePairs.vector_limit
