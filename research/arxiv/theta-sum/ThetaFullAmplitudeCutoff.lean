import ThetaProductCutoff
import ThetaPrimeAmplitudeLimit
import ThetaIndividualPrimitiveFourth

/-! The rectangular Euler cutoff approximates the actual theta amplitude in the prime-character mean. -/
namespace Arxiv.«2501.03234».ThetaFullAmplitudeCutoff
open Finset Filter Real DirichletCharacter ThetaProductCutoff ThetaSmoothEulerApproximation
open ThetaUniformCorrectionProduct ThetaConductorFactorProduct ThetaPrimeCharacterRMS
open ThetaPrimeAmplitudeModel ThetaPrimitiveMomentLower ThetaDirichletEuler
noncomputable section

theorem fourth : ∃ B : ℝ,0<B ∧ ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    ∑ χ∈good p,‖LFunction χ 1‖^4 ≤ B*p.totient := by
  obtain ⟨B,hB,H⟩ := ThetaIndividualPrimitiveFourth.original
  refine ⟨B,hB,?_⟩
  filter_upwards [H,eventually_gt_atTop (2:ℕ)] with p h hp
  intro inst
  have h' := @h inferInstance ((Fact.out (p:=p.Prime)).odd_of_ne_two hp.ne')
  have T : (p.totient:ℝ)≤p := by exact_mod_cast Nat.totient_le p
  have E := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right T (Nat.cast_nonneg (α:=ℝ) p.totient)) hB.le
  apply le_of_mul_le_mul_left (a:=(p:ℝ)) _ (Nat.cast_pos.mpr (Fact.out (p:=p.Prime)).pos)
  nlinarith only [h',E]

variable {p : ℕ} [Fact p.Prime]

theorem row (s : Finset OddPrime) (χ : DirichletCharacter ℂ p) {δ : ℝ} (hδ : δ≤1)
    (hc : ‖(∑' n, weight χ n)-partialCorrection (family s) χ‖≤δ) :
    ‖target χ-finiteAmplitude s χ‖^2 ≤ 162*δ^2*‖LFunction χ 1‖^4+
      4050*‖LFunction χ 1^2-partialEuler (numbers s) χ^2‖^2 := by
  let W := ∑' n,weight χ n
  let U := partialCorrection (family s) χ
  let L := LFunction χ 1
  let E := partialEuler (numbers s) χ
  let a := ((2:ℂ)-χ 2)^2
  have hn : ‖U‖≤5 := by
    have h := norm_sub_norm_le U W
    rw [norm_sub_rev] at h
    linarith only [h,hc,hδ,ThetaConductorDecay.product_upper χ]
  have ha : ‖a‖≤9 := by simpa only [a,norm_pow,show (9:ℝ)=3^2 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (two_bound χ) 2
  have eq : target χ-finiteAmplitude s χ=a*(W-U)*L^2+a*U*(L^2-E^2) := by
    dsimp [target,finiteAmplitude,a,L,W,U,E]
    ring
  have h : ‖target χ-finiteAmplitude s χ‖ ≤ 9*δ*‖L‖^2 + 45*‖L^2-E^2‖ := by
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
    ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],2*(∑ χ∈good p,‖target χ-finiteAmplitude s χ‖^2)≤ε*p.totient := by
  obtain ⟨B,hB,hF⟩ := fourth
  let δ := min 1 (sqrt (ε/(648*B)))
  have hd : 0<δ := lt_min (by norm_num) (sqrt_pos_of_pos (by positivity))
  have hb : 324*δ^2*B ≤ ε/2 := by
    have h := pow_le_pow_left₀ hd.le (min_le_right 1 (sqrt (ε/(648*B)))) 2
    rw [sq_sqrt (by positivity)] at h
    have hh := (le_div_iff₀ (by positivity : 0<648*B)).mp h
    linarith only [hh]
  obtain ⟨M,hM⟩ := (ThetaSmoothEulerApproximation.approximates (show 0<ε/8100 by positivity)).exists
  filter_upwards [cofinal.eventually (uniform hd),covers M] with s hC hS
  filter_upwards [hF,hM (numbers s) (primes s) hS] with p hF hL
  intro inst
  have H := sum_le_sum (s:=good p) (fun χ _ => row s χ (min_le_left _ _) (hC χ).le)
  simp only [sum_add_distrib,←mul_sum] at H
  have b := mul_le_mul_of_nonneg_left (@hF inst) (by positivity : 0≤162*δ^2)
  have d := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α:=ℝ) p.totient)
  have l := @hL inst
  nlinarith only [H,b,d,l]

theorem near {ε : ℝ} (he : 0<ε) : ∀ᶠ s : Finset OddPrime in atTop,∀ᶠ p : ℕ in atTop,
    ∀ [Fact p.Prime],|rms (p:=p) target-rms (p:=p) (finiteAmplitude s)|≤ε := by
  filter_upwards [quadratic (sq_pos_of_pos he)] with s h
  filter_upwards [h] with p h
  intro inst
  exact close _ _ he.le (@h inst)

#print axioms fourth
#print axioms row
#print axioms near
end
end Arxiv.«2501.03234».ThetaFullAmplitudeCutoff
