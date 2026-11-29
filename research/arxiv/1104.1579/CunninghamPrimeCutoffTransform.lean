import CunninghamNormalizedSampleMoments
import CunninghamPrimeProjectionApproximation

/-! The characteristic functions for actual factor counts and a fixed
prime cutoff agree asymptotically on the uniform ordinary prime sample. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real Topology PrivateFactors
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]

def seedCF (a : ι→ℝ) (b exclusive : ι→Bool) (i : ι→ℕ) (H x : ℕ) :=
  transform (seedWeight x) (fun p => projection a b exclusive i H x p/scale x)

def cutoffCF (a : ι→ℝ) (b : ι→Bool) (i : ι→ℕ) (H h x : ℕ) :=
  transform (seedWeight x) (fun p => truncated a b i H h x p/scale x)

theorem seed_cutoff_cf (a : ι→ℝ) (b exclusive : ι→Bool) (i : ι→ℕ) (H : ℕ) {h : ℕ}
    (hi : ∀ j,i j∈Icc 1 H) (hp : 0<h) :
    Tendsto (fun x => seedCF a b exclusive i H x-cutoffCF a b i H h x) atTop (𝓝 0) := by
  obtain ⟨C,cn,bound⟩ := projection_approximation a b exclusive i H hi hp
  have lim : Tendsto (fun x => C/scale x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop scale_top
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ lim
  filter_upwards [bound,eventually_ge_atTop 2] with x all hx
  simp only [seedCF,cutoffCF,transform,←sum_sub_distrib,←mul_sub]
  have wp (p : x.primesLE) : 0≤ seedWeight x p := by dsimp [seedWeight];positivity
  apply (weighted_norm _ wp _).trans
  calc
    _ ≤ ∑ p : x.primesLE,seedWeight x p*(C/scale x) := by
      apply sum_le_sum
      intro p _
      apply mul_le_mul_of_nonneg_left _ (wp p)
      apply (phase_lipschitz ..).trans
      rw [←sub_div,abs_div,abs_of_nonneg (show 0≤ scale x from sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right (all p p.2) (sqrt_nonneg _)
    _ = _ := by rw [←sum_mul,seed_weight_one hx,one_mul]

#print axioms seed_cutoff_cf
end
end CunninghamChain.OrbitMoments
