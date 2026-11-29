import ThetaMixedAmplitudeLimit
import ThetaLevelCoefficients

/-! Ordinary prime averaging eliminates a fixed nonprincipal character times any coefficient with a prime limit. -/
namespace Arxiv.«2501.03234».ThetaPrimeCharacterCancellation
open Finset Filter Topology Complex DirichletCharacter ThetaPrimitiveSpectrum ThetaLevelCoefficients
open ThetaNaturalPrimeMeans ThetaDirichletRows ThetaPrimeAmplitudeLimit
noncomputable section

theorem cesaro {f : ℕ → ℂ} {z : ℂ} (h : Tendsto f primes (𝓝 z)) :
    Tendsto (primeMeanC f) atTop (𝓝 z) := by
  apply complex_limit
  · simp only [meanC_re];apply prime_mean_of_convergence;intro ε he
    have H := Metric.tendsto_nhds.mp (continuous_re.continuousAt.tendsto.comp h) ε he
    simpa only [primes,eventually_inf_principal,Set.mem_ofPred_eq,Function.comp_apply,Real.dist_eq] using H
  · simp only [meanC_im];apply prime_mean_of_convergence;intro ε he
    have H := Metric.tendsto_nhds.mp (continuous_im.continuousAt.tendsto.comp h) ε he
    simpa only [primes,eventually_inf_principal,Set.mem_ofPred_eq,Function.comp_apply,Real.dist_eq] using H

theorem original (hAP : ProgressionMangoldt) {d : ℕ} [NeZero d] {η : DirichletCharacter ℂ d} (hne : η≠1)
    {f : ℕ → ℂ} {z : ℂ} (h : Tendsto f primes (𝓝 z)) :
    Tendsto (primeMeanC (fun p => symbol η p*f p)) atTop (𝓝 0) := by
  let e := fun p => symbol η p*(f p-z)
  have he : Tendsto e primes (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_iff_norm_sub_tendsto_zero.mp h)
    intro p;rw [show e p=_ from rfl,norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (η.norm_le_one (p:ZMod d)) (norm_nonneg (f p-z))
  have a := cesaro he
  have b := (character_mean η hAP).mul_const z
  rw [if_neg hne,zero_mul] at b
  have T := a.add b
  rw [zero_add] at T
  apply T.congr;intro X
  simp only [e,primeMeanC,mul_sub,sum_sub_distrib,←sum_mul,sub_div]
  ring

#print axioms cesaro
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeCharacterCancellation
