import ThetaRamifiedEulerFactors
import ThetaRamifiedCharacterMean
import ThetaRamifiedMomentBudget

/-! Uniform approximation of the theta amplitudes at arbitrary odd conductors by finite local factors. -/
namespace Arxiv.«2501.03234».ThetaRamifiedAmplitudeCutoff
open Finset Filter Real DirichletCharacter ThetaProductCutoff ThetaConductorFactorProduct
open ThetaRamifiedEulerApproximation ThetaRamifiedCharacterMean ThetaRamifiedMomentBudget
open ThetaPrimitiveMomentLower ThetaDirichletEuler ThetaUniformCorrectionProduct
open ThetaRamifiedEulerFactors (ramValue)
noncomputable section
variable {q : ℕ} [NeZero q]

private theorem two_bound (χ : DirichletCharacter ℂ q) : ‖(2:ℂ)-χ 2‖≤3 := by
  apply (norm_sub_le ..).trans;rw [Complex.norm_ofNat];linarith only [χ.norm_le_one (2:ZMod q)]

theorem row (s : Finset OddPrime) (χ : DirichletCharacter ℂ q) {δ : ℝ} (hδ : δ≤1)
    (hc : ‖(∑' n, weight χ n)-partialCorrection (family s) χ‖≤δ) :
    ‖target χ-ThetaRamifiedEulerFactors.finiteAmplitude s χ‖^2 ≤ 162*δ^2*‖LFunction χ 1‖^4+
      4050*‖LFunction χ 1^2-localProduct (numbers s) χ^2‖^2 := by
  let W := ∑' n,weight χ n
  let U := partialCorrection (family s) χ
  let L := LFunction χ 1
  let E := localProduct (numbers s) χ
  let a := ((2:ℂ)-χ 2)^2
  have hn : ‖U‖≤5 := by
    have h := norm_sub_norm_le U W
    rw [norm_sub_rev] at h
    linarith only [h,hc,hδ,ThetaConductorDecay.product_upper χ]
  have ha : ‖a‖≤9 := by simpa only [a,norm_pow,show (9:ℝ)=3^2 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (two_bound χ) 2
  have eq : target χ-ThetaRamifiedEulerFactors.finiteAmplitude s χ=a*(W-U)*L^2+a*U*(L^2-E^2) := by
    dsimp [target,ThetaRamifiedEulerFactors.finiteAmplitude,a,L,W,U,E]
    ring
  have h : ‖target χ-ThetaRamifiedEulerFactors.finiteAmplitude s χ‖ ≤ 9*δ*‖L‖^2 + 45*‖L^2-E^2‖ := by
    rw [eq]
    apply (norm_add_le ..).trans
    simp only [norm_mul,norm_pow]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right (mul_le_mul ha hc (norm_nonneg _) (by norm_num)) (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_right ((mul_le_mul ha hn (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)
  have e := pow_le_pow_left₀ (norm_nonneg _) h 2
  change _≤162*δ^2*‖L‖^4+4050*‖L^2-E^2‖^2
  nlinarith only [e,sq_nonneg (9*δ*‖L‖^2-45*‖L^2-E^2‖)]

theorem quadratic {ε : ℝ} (he : 0<ε) : ∀ᶠ s : Finset OddPrime in atTop,
    ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    ∑ χ∈good q,‖target χ-ThetaRamifiedEulerFactors.finiteAmplitude s χ‖^2≤ε*(good q).card := by
  obtain ⟨B,hB,hF⟩ := ThetaRamifiedMomentBudget.fourth
  let δ := min 1 (sqrt (ε/(324*B)))
  have hd : 0<δ := lt_min (by norm_num) (sqrt_pos_of_pos (by positivity))
  have hb : 162*δ^2*B ≤ ε/2 := by
    have h := pow_le_pow_left₀ hd.le (min_le_right 1 (sqrt (ε/(324*B)))) 2
    rw [sq_sqrt (by positivity)] at h
    have hh := (le_div_iff₀ (by positivity : 0<324*B)).mp h
    linarith only [hh]
  obtain ⟨M,hM⟩ := (ThetaRamifiedEulerApproximation.original (show 0<ε/8100 by positivity)).exists
  filter_upwards [cofinal.eventually (ThetaUniformCorrectionProduct.uniform hd),ThetaProductCutoff.covers M] with s hC hS
  filter_upwards [hF,hM (numbers s) (primes s) hS] with q hF hL
  intro inst ho
  have H := sum_le_sum (s:=good q) (fun χ _ => row s χ (min_le_left _ _) (hC χ).le)
  simp only [sum_add_distrib,←mul_sum] at H
  have b := mul_le_mul_of_nonneg_left (@hF inst ho) (by positivity : 0≤162*δ^2)
  have d := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) (good q).card)
  have l := @hL inst ho
  nlinarith only [H,b,d,l]

theorem near {ε : ℝ} (he : 0<ε) : ∀ᶠ s : Finset OddPrime in atTop,∀ᶠ q : ℕ in atTop,
    ∀ [NeZero q],Odd q → |avg (q:=q) target-avg (q:=q) (ThetaRamifiedEulerFactors.finiteAmplitude s)|≤ε := by
  filter_upwards [quadratic (sq_pos_of_pos he)] with s h
  filter_upwards [h] with q h
  intro inst ho
  exact close he.le _ _ (@h inst ho)

#print axioms quadratic
#print axioms near
end
end Arxiv.«2501.03234».ThetaRamifiedAmplitudeCutoff
