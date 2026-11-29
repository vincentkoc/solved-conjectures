import ThetaNonlinearClassVariance
import ThetaPrimeConductorProduct

/-! A single uniform Lipschitz bound compares every reduced prime class with the global residual law. -/
namespace Arxiv.«2501.03234».ThetaPrimeClassTransport
open Finset Filter Topology Real MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeAmplitudeLimit ThetaNonlinearClassVariance ThetaPrimeLawFibres
open ThetaPrimeDivisibleMass ThetaShortConditionalLaw ThetaPrimeConductorProduct
noncomputable section

def radius (q : ℕ) : ℝ := sqrt ((q.totient:ℝ)*multipleMass q)

theorem real_bias (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q : ℕ} [NeZero q] (hq : q.Prime) (u : (ZMod q)ˣ) {φ : ℝ → ℝ} (hp : LipschitzWith 1 φ) :
    |(∫ t,φ t ∂(law F (positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u))))-
      (∫ t,φ t ∂(haarLaw F))| ≤ radius q := by
  have b := ThetaNonlinearClassVariance.original hAP hF hq hp
  have hφ : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  change (∑ u,(bias q F φ u)^2)/(q.totient:ℝ) ≤ _ at b
  have H := (single_le_sum (s:=univ) (f:=fun u => (bias q F φ u)^2) (fun u _ => sq_nonneg _) (mem_univ u)).trans ((div_le_iff₀ hφ).mp b)
  have E : (∫ t,φ t ∂(haarLaw F))=∫ x,φ (F x) ∂haar :=
    integral_map (Lp.aestronglyMeasurable F).aemeasurable hp.continuous.aestronglyMeasurable
  rw [←ThetaPrimeLawFibres.law q hAP F u hp.continuous,E]
  change |bias q F φ u| ≤ sqrt _
  rw [mul_comm (multipleMass q)] at H
  exact (Real.le_sqrt (abs_nonneg _) ((sq_nonneg _).trans H)).mpr (by simpa only [sq_abs] using H)

theorem scaled : Tendsto (fun q : ℕ => sqrt (q:ℝ)*radius q) primes (𝓝 (sqrt constantSum)) := by
  have R := ThetaPrimeConductorLimit.ratio.inv₀ (by norm_num : (1:ℝ)≠0)
  simp only [inv_one] at R
  have H := Real.continuous_sqrt.continuousAt.tendsto.comp (R.mul ThetaPrimeDivisibleMass.original)
  rw [one_mul] at H
  apply H.congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards with q hq
  change sqrt (((q:ℝ)/q.totient)⁻¹*((q:ℝ)^2*multipleMass q))=sqrt (q:ℝ)*radius q
  rw [radius,←Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  have hn : (q:ℝ)≠0 := Nat.cast_ne_zero.mpr hq.ne_zero
  rw [inv_div];field_simp

theorem small : Tendsto radius primes (𝓝 0) := by
  have up := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).mono_left (show primes ≤ atTop from inf_le_left)
  have H := scaled.div_atTop up
  apply H.congr'
  rw [Filter.EventuallyEq,primes,eventually_inf_principal]
  filter_upwards with q hq
  change (sqrt (q:ℝ)*radius q)/sqrt (q:ℝ)=radius q
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq.pos)).ne'

#print axioms real_bias
#print axioms scaled
#print axioms small
end
end Arxiv.«2501.03234».ThetaPrimeClassTransport
