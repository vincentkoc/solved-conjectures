import Green53WalshVarianceScaling
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Uniform

/-! # Weak Gaussian laws for sparse families of parity readings -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def sample (A : Finset (V J)) (a : V J → ℝ) (x : V J) : ℝ :=
  ∑ r∈A,a r*(Green51Hadamard.sign (form r x):ℝ)

noncomputable def law (A : Finset (V J)) (a : V J → ℝ) : ProbabilityMeasure ℝ :=
  let μ := (PMF.uniformOfFintype (V J)).map (sample A a)
  ⟨μ.toMeasure,inferInstance⟩

theorem law_characteristic (A : Finset (V J)) (a : V J → ℝ) (t : ℝ) :
    charFun (law A a) t = cubeMean A (fun r => t*a r) := by
  classical
  let μ := PMF.uniformOfFintype (V J)
  have meas : Measurable (sample A a) := measurable_of_countable _
  change charFun (μ.map (sample A a)).toMeasure t=_
  rw [←PMF.toMeasure_map _ μ meas,charFun_apply_real,integral_map meas.aemeasurable (by fun_prop),
    μ.integral_eq_tsum _ Integrable.of_finite,tsum_fintype]
  unfold cubeMean
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro x _
  have phase : (t:ℂ)*(sample A a x:ℂ)*Complex.I = Complex.I*∑ r∈A,((t*a r:ℝ):ℂ)*character r x := by
    simp only [sample,character,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_intCast]
    rw [mul_sum]
    ring_nf
  simp only [μ,PMF.uniformOfFintype_apply,ENNReal.toReal_inv,ENNReal.toReal_natCast,Complex.real_smul,
    V,Fintype.card_fun,show Fintype.card Green53SparseFrameReadings.F=2 by decide,phase]
  push_cast
  ring

theorem scalar_gaussian {J : ℕ → Type*} [∀ n,Fintype (J n)] (A : (n:ℕ) → Finset (V (J n)))
    (a : (n:ℕ) → V (J n) → ℝ) (D : ℕ → ℕ) (h : ℕ → ℝ) {K C : ℝ} (cn : 0≤C)
    (growth : Tendsto h atTop atTop) (sparse : Tendsto (fun n => (D n:ℝ)/h n) atTop (𝓝 0))
    (size : ∀ᶠ n in atTop, ((A n).card:ℝ)≤K*(h n)^2)
    (width : ∀ᶠ n in atTop, ∀ r∈A n, |a n r|≤C/h n)
    (structure_ok : ∀ᶠ n in atTop, 0∉A n ∧ ∀ j,(active (A n) j).card≤D n)
    (v : NNReal) (variance : Tendsto (fun n => ∑ r∈A n,(a n r)^2) atTop (𝓝 (v:ℝ))) :
    Tendsto (fun n => law (A n) (a n)) atTop (𝓝 (⟨gaussianReal 0 v,inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  let c (n:ℕ) (r:V (J n)) := t*a n r
  have w : ∀ᶠ n in atTop, ∀ r∈A n,|c n r|≤(|t| * C)/h n := by
    filter_upwards [width] with n wn r hr
    simpa only [c,abs_mul,mul_div_assoc] using mul_le_mul_of_nonneg_left (wn r hr) (abs_nonneg t)
  have small := normalized_characteristics A c D h (mul_nonneg (abs_nonneg t) cn) growth sparse size w structure_ok
  have vl : Tendsto (fun n => ∑ r∈A n,-(c n r)^2/2) atTop (𝓝 (-(t^2*(v:ℝ))/2)) := by
    simpa only [c,mul_pow,←sum_div,sum_neg_distrib,←mul_sum] using (variance.const_mul (t^2)).neg.div_const 2
  have limit := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp vl)
  have rem : Tendsto (fun n => cubeMean (A n) (c n)-(Real.exp (∑ r∈A n,-(c n r)^2/2):ℂ)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr small
  simp only [law_characteristic]
  change Tendsto (fun n => cubeMean (A n) (c n)) atTop (𝓝 (charFun (gaussianReal 0 v) t))
  rw [charFun_gaussianReal]
  have result : Tendsto (fun n => cubeMean (A n) (c n)) atTop (𝓝 (Real.exp (-(t^2*(v:ℝ))/2):ℂ)) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using rem.add limit
  convert result using 2 <;> push_cast <;> simp <;> congr 1 <;> ring
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.sample
#print axioms Green53WalshSyndromeCounts.law
#print axioms Green53WalshSyndromeCounts.law_characteristic
#print axioms Green53WalshSyndromeCounts.scalar_gaussian
