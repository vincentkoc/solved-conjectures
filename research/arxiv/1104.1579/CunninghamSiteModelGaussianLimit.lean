import CunninghamNormalizedOrbitSteps
import CunninghamProductEvenRemainder
import CunninghamProductGaussianEstimate

/-! Gaussian limit and geometric Taylor-remainder estimates for the
independent site model, with a bound independent of the chosen cutoff. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real Topology PrivateFactors
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]

def modelCF (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h x : ℕ) :=
  transform drawWeight (fun ω => simulated a b i H h x ω/scale x)

private theorem transform_type {A : Type*} (w X : A→ℝ) (i j : Fintype A) :
    @transform A i w X=@transform A j w X := congrArg (fun f => @transform A f w X) (Subsingleton.elim i j)

private theorem moment_type {A : Type*} (w X : A→ℝ) (k : ℕ) (i j : Fintype A) :
    @moment A i w X k=@moment A j w X k := congrArg (fun f => @moment A f w X k) (Subsingleton.elim i j)

private theorem cf_bound (tay : ImaginaryTaylor) (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    (H h x : ℕ) (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j)))
    (small : width a x≤1) :
    ‖modelCF a b i H h x-(exp (-(stepVariance a b i H h x)/2):ℂ)‖≤2*width a x*stepVariance a b i H h x := by
  let S := Window H h x
  have q := product_gaussian tay (unitWeight S) (fun q z => step a b i q z)
    (fun q z => by dsimp [unitWeight];positivity) unit_weight_sum (step_centered a b i hi apart)
    (width_nonneg a x) small (step_bound a b i)
  simp only [modelCF,simulated_scaled]
  convert q using 3
  · apply transform_type
  · rfl
  · rfl

theorem model_cf_limit (tay : ImaginaryTaylor) (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    (H : ℕ) {h : ℕ} (hp : 0<h) (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j))) :
    Tendsto (modelCF a b i H h) atTop (𝓝 (exp (-(∑ j,(a j)^2)/2):ℂ)) := by
  have vl := step_variance_limit a b i H hp hi apart
  have wl := width_limit a
  have err := (wl.const_mul 2).mul vl
  simp only [mul_zero,zero_mul] at err
  have near : Tendsto (fun x => modelCF a b i H h x-(exp (-(stepVariance a b i H h x)/2):ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ err
    filter_upwards [wl.eventually_le_const (by norm_num : (0:ℝ)<1)] with x small
    exact cf_bound tay a b i H h x hi apart small
  have normal := Complex.continuous_ofReal.continuousAt.tendsto.comp ((vl.neg.div_const 2).rexp)
  simpa only [sub_add_cancel,zero_add,Function.comp_def] using near.add normal

theorem model_even_remainder (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ)
    (H : ℕ) {h : ℕ} (hp : 0<h) (hi : ∀ j,i j∈Icc 1 H) (apart : Function.Injective (fun j => (b j,i j))) (K : ℕ) :
    ∀ᶠ x : ℕ in atTop,
      moment drawWeight (fun ω => simulated a b i H h x ω/scale x) (2*K)/((2*K).factorial:ℝ)≤
        (1/2:ℝ)^(2*K)*(2*exp (4*((∑ j,(a j)^2)+1))) := by
  have vl := step_variance_limit a b i H hp hi apart
  filter_upwards [(width_limit a).eventually_le_const (by norm_num : (0:ℝ)<1/2),
    vl.eventually_le_const (show (∑ j,(a j)^2)<(∑ j,(a j)^2)+1 by linarith)] with x small vmax
  let S := Window H h x
  have e := product_even_bound (unitWeight S) (fun q z => step a b i q z)
    (fun q z => by dsimp [unitWeight];positivity) unit_weight_sum (step_centered a b i hi apart)
    (fun q z => (step_bound a b i q z).trans small) K
  apply le_trans _ (show (1/2:ℝ)^(2*K)*(2*exp (4*stepVariance a b i H h x))≤
    (1/2:ℝ)^(2*K)*(2*exp (4*((∑ j,(a j)^2)+1))) by gcongr)
  simp only [simulated_scaled]
  convert e using 2
  · rfl
  · apply moment_type
  · rfl

#print axioms model_cf_limit
#print axioms model_even_remainder
end
end CunninghamChain.OrbitMoments
