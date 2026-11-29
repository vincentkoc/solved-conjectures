import HosoyaPrimeGcdModelLimit

/-! The probability law of the full gcd and uniform convergence of the
ordinary prime histograms in total variation. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Topology CunninghamChain.PrimeSeedSieve
open scoped Classical
noncomputable section

theorem coordinate_limit (bv : BombieriVinogradov) (c r d k : ℕ) (dp : 0<d) :
    Tendsto (fun j => model j c r d k) atTop (𝓝 (law c r d k)) :=
  (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).continuous.continuousAt.tendsto.comp
    (model_tendsto bv c r d dp)

theorem probability_law (bv : BombieriVinogradov) (c r d : ℕ) (dp : 0<d) :
    (∀ k,0≤law c r d k) ∧ HasSum (fun k => law c r d k) 1 ∧ law c r d 0=0 := by
  have pos (k : ℕ) : 0≤law c r d k := le_of_tendsto_of_tendsto tendsto_const_nhds
    (coordinate_limit bv c r d k dp) (Eventually.of_forall fun j => model_nonneg j c r d k)
  have normed : ‖law c r d‖=1 := tendsto_nhds_unique (model_tendsto bv c r d dp).norm
    (by simpa only [model_norm] using (tendsto_const_nhds (f:=atTop) (x:=(1:ℝ))))
  have total := lp.hasSum_norm (p:=1) (by norm_num) (law c r d)
  have zero (j : ℕ) : model j c r d 0=0 := by
    have ne (p : ℕ) : clipped j.factorial c r d p ≠ 0 :=
      (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos j)).ne'
    simp [model,residueLaw,histogram_val,ne]
  refine ⟨pos,?_,tendsto_nhds_unique (coordinate_limit bv c r d 0 dp) ?_⟩
  · simpa only [ENNReal.toReal_one,Real.rpow_one,normed,Real.norm_eq_abs,abs_of_nonneg (pos _)] using total
  · simp only [zero];exact tendsto_const_nhds

theorem total_variation_limit (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ x : ℕ in atTop, ∀ r≤x.sqrt, ‖empirical x (value c r d)-law c r d‖<ε := by
  have third : 0<ε/3 := by positivity
  obtain ⟨J,clip⟩ := empirical_clipping bv c d dp third
  obtain ⟨j,modelok,high⟩ := ((uniform_model_limit bv c d dp third).and (eventually_ge_atTop J)).exists
  filter_upwards [clip,clipped_approximation bv j third] with x ok approx
  intro r hr
  let a := empirical x (value c r d)
  let b := empirical x (clipped j.factorial c r d)
  let m := model j c r d
  let v := law c r d
  have h₁ : dist a b<ε/3 := by rw [dist_comm,dist_eq_norm];exact ok j high r hr
  have h₂ : dist b m<ε/3 := by rw [dist_eq_norm];exact approx c r d
  have h₃ : dist m v<ε/3 := modelok r
  change ‖a-v‖<ε
  rw [←dist_eq_norm]
  linarith only [dist_triangle a b v,dist_triangle b m v,h₁,h₂,h₃]

#print axioms probability_law
#print axioms total_variation_limit
end
end Arxiv.«2211.10788».ShiftedGcdLaw
