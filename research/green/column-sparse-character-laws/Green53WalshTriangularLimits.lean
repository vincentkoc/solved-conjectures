import Green53SparseCharacteristicComparison

/-! # Gaussian characteristic limits for triangular arrays of distinct binary parities -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset Filter Topology
open scoped Classical
variable {J : ℕ → Type*} [∀ n,Fintype (J n)]

theorem gaussian_error_tends (A : (n:ℕ) → Finset (V (J n))) (t : (n:ℕ) → V (J n) → ℝ)
    (D : ℕ → ℕ) (w : ℕ → ℝ) (width : ∀ᶠ n in atTop, ∀ r∈A n,|t n r|≤w n)
    (cap : ∀ᶠ n in atTop, 0≤w n ∧ w n≤1 ∧ 2*(D n:ℝ)*w n≤1)
    (structural : ∀ᶠ n in atTop, 0∉A n ∧ ∀ j,(active (A n) j).card≤D n)
    (cubic : Tendsto (fun n => ((A n).card:ℝ)*2*D n*(w n)^3) atTop (𝓝 0))
    (quartic : Tendsto (fun n => ((A n).card:ℝ)*(w n)^4) atTop (𝓝 0)) :
    Tendsto (fun n => ‖cubeMean (A n) (t n) -
      (Real.exp (∑ r∈A n,-(t n r)^2/2):ℂ)‖) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
  · filter_upwards [width,cap,structural] with n wid c st
    exact gaussian_comparison (A n) (t n) (D n) c.1 c.2.1 wid c.2.2 st.1 st.2
  · simpa only [Function.comp_apply,Real.exp_zero,sub_self,zero_add] using ((Real.continuous_exp.continuousAt.tendsto.comp cubic).sub (tendsto_const_nhds (x:=(1:ℝ)))).add quartic

theorem gaussian_limit (A : (n:ℕ) → Finset (V (J n))) (t : (n:ℕ) → V (J n) → ℝ)
    (D : ℕ → ℕ) (w : ℕ → ℝ) (width : ∀ᶠ n in atTop, ∀ r∈A n,|t n r|≤w n)
    (cap : ∀ᶠ n in atTop, 0≤w n ∧ w n≤1 ∧ 2*(D n:ℝ)*w n≤1)
    (structural : ∀ᶠ n in atTop, 0∉A n ∧ ∀ j,(active (A n) j).card≤D n)
    (cubic : Tendsto (fun n => ((A n).card:ℝ)*2*D n*(w n)^3) atTop (𝓝 0))
    (quartic : Tendsto (fun n => ((A n).card:ℝ)*(w n)^4) atTop (𝓝 0))
    {v : ℝ} (variance : Tendsto (fun n => ∑ r∈A n,(t n r)^2) atTop (𝓝 v)) :
    Tendsto (fun n => cubeMean (A n) (t n)) atTop (𝓝 (Real.exp (-v/2):ℂ)) := by
  have close := gaussian_error_tends A t D w width cap structural cubic quartic
  have realLimit : Tendsto (fun n => Real.exp (∑ r∈A n,-(t n r)^2/2)) atTop (𝓝 (Real.exp (-v/2))) := by
    simp only [←sum_div,sum_neg_distrib]
    exact Real.continuous_exp.continuousAt.tendsto.comp (variance.neg.div_const 2)
  have complexLimit := Complex.continuous_ofReal.continuousAt.tendsto.comp realLimit
  have remainder : Tendsto (fun n => cubeMean (A n) (t n)-(Real.exp (∑ r∈A n,-(t n r)^2/2):ℂ)) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr close
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using remainder.add complexLimit
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.gaussian_error_tends
#print axioms Green53WalshSyndromeCounts.gaussian_limit
