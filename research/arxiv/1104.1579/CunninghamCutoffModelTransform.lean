import CunninghamSiteModelGaussianLimit
import CunninghamPrimeCutoffTransform

/-! Comparison of the two characteristic functions at each even order.
The fixed root cutoff can depend on the order; the remainder constant
depends only on the coefficient vector. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real Topology PrimeSeedSieve
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]

def remainderBound (a : ι→ℝ) (K : ℕ) :=
  (1/2:ℝ)^(2*K)*(2*exp (4*((∑ j,(a j)^2)+1)))

theorem remainder_limit (a : ι→ℝ) : Tendsto (remainderBound a) atTop (𝓝 0) := by
  have geom := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)^2) (by norm_num : (1/2:ℝ)^2<1)
  unfold remainderBound
  simpa only [pow_mul,zero_mul] using geom.mul_const (2*exp (4*((∑ j,(a j)^2)+1)))

theorem cutoff_model_error (tay : ImaginaryTaylor) (bv : BombieriVinogradov)
    (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h K : ℕ) (hi : ∀ j,i j∈Icc 1 H)
    (apart : Function.Injective (fun j => (b j,i j))) (hk : 4*(2*K+1)≤h) :
    ∃ e : ℕ→ℝ,Tendsto e atTop (𝓝 0) ∧ ∀ᶠ x : ℕ in atTop,
      ‖cutoffCF a b i H h x-modelCF a b i H h x‖≤e x+2*remainderBound a K := by
  let A (x j : ℕ) := moment (seedWeight x) (fun p => truncated a b i H h x p/scale x) j
  let B (x j : ℕ) := moment drawWeight (fun ω => simulated a b i H h x ω/scale x) j
  let E (x : ℕ) := ∑ j∈range (2*K),‖coeff j‖*|A x j-B x j|
  have gap (j : ℕ) (le : j≤2*K) : Tendsto (fun x => A x j-B x j) atTop (𝓝 0) :=
    normalized_transfer bv a b i H j h hi (by omega)
  have el : Tendsto E atTop (𝓝 0) := by
    have t := tendsto_finsetSum (range (2*K)) (f:=fun j x => ‖coeff j‖*|A x j-B x j|)
      (fun j hj => ((gap j (mem_range.mp hj).le).abs).const_mul (‖coeff j‖))
    simpa only [abs_zero,mul_zero,sum_const_zero] using t
  let d : ℝ := (2*K).factorial
  refine ⟨fun x => E x+(A x (2*K)-B x (2*K))/d,?_,?_⟩
  · simpa only [zero_div,add_zero] using el.add ((gap (2*K) le_rfl).div_const d)
  filter_upwards [model_even_remainder a b i H (h:=h) (by omega) hi apart K] with x rem
  have w (p : x.primesLE) : 0 ≤ seedWeight x p := by dsimp [seedWeight];positivity
  have comp := transform_comparison tay (seedWeight x) (fun p => truncated a b i H h x p/scale x)
    drawWeight (fun ω => simulated a b i H h x ω/scale x) w draw_weight_nonneg K
  change ‖cutoffCF a b i H h x-modelCF a b i H h x‖≤E x+(A x (2*K)+B x (2*K))/d at comp
  change B x (2*K)/d≤remainderBound a K at rem
  apply comp.trans
  rw [add_div,sub_div]
  linarith

#print axioms cutoff_model_error
end
end CunninghamChain.OrbitMoments
