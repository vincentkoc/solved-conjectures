import CunninghamCutoffModelTransform

/-! Joint characteristic-function convergence at ordinary prime seeds.
Every marked site can independently use its full or private factor count. -/
namespace CunninghamChain.OrbitMoments
open Finset Filter Real Topology PrimeSeedSieve
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem prime_cf_limit_of_bv (tay : ImaginaryTaylor) (bv : BombieriVinogradov) (a : ι→ℝ)
    (b exclusive : ι→Bool) (i : ι→ℕ) (H : ℕ) (hi : ∀ j,i j∈Icc 1 H)
    (apart : Function.Injective (fun j => (b j,i j))) :
    Tendsto (seedCF a b exclusive i H) atTop (𝓝 (exp (-(∑ j,(a j)^2)/2):ℂ)) := by
  let G : ℂ := (exp (-(∑ j,(a j)^2)/2):ℂ)
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨K,small⟩ := ((remainder_limit a).eventually_lt_const (by linarith : 0<ε/4)).exists
  let h := 4*(2*K+1)
  have hp : 0<h := by dsimp [h];omega
  obtain ⟨e,elim,estimate⟩ := cutoff_model_error tay bv a b i H h K hi apart le_rfl
  have left := (tendsto_zero_iff_norm_tendsto_zero.mp (seed_cutoff_cf a b exclusive i H (h:=h) hi hp))
  have right := tendsto_iff_norm_sub_tendsto_zero.mp (model_cf_limit tay a b i H hp hi apart)
  have total := (left.add elim).add right
  simp only [add_zero] at total
  filter_upwards [estimate,total.eventually_lt_const (by linarith : 0<ε/2)] with x comp tol
  have first := dist_triangle (seedCF a b exclusive i H x) (cutoffCF a b i H h x) (modelCF a b i H h x)
  have second := dist_triangle (seedCF a b exclusive i H x) (modelCF a b i H h x) G
  simp only [dist_eq_norm] at first second ⊢
  change ‖seedCF a b exclusive i H x-G‖<ε
  change ‖seedCF a b exclusive i H x-cutoffCF a b i H h x‖+e x+‖modelCF a b i H h x-G‖<ε/2 at tol
  linarith

#print axioms prime_cf_limit_of_bv
end
end CunninghamChain.OrbitMoments
