import ThetaPrimitiveMomentAbsorption
import ThetaShortPrimitiveFourth
import ThetaLValueFourthTruncation
import ThetaExactPrimitivePopulation

/-! The fourth moment at one on primitive odd characters, uniformly at every large odd conductor. -/
namespace Arxiv.«2501.03234».ThetaIndividualPrimitiveFourth
open Finset Filter DirichletCharacter ThetaPrimitiveMomentScale ThetaLValueFourthTruncation
open ThetaHarmonicProductGrid ThetaPrimitiveMomentLower ThetaConductorHarmonicTail
noncomputable section

theorem original : ∃ B : ℝ, 0 < B ∧ ∀ᶠ q : ℕ in atTop, ∀ [NeZero q], _root_.Odd q →
    (q:ℝ)*(∑ χ∈good q, ‖LFunction χ 1‖^4) ≤ B*(q.totient:ℝ)^2 := by
  obtain ⟨A,hA,dA⟩ := bounded
  refine ⟨8*A+1,by positivity,?_⟩
  filter_upwards [parameters] with q hp
  intro inst ho
  obtain ⟨hx,hD,hL,hn,hn',hN,hNq,hφ⟩ := hp
  let x := scale q
  let N := cutoff q
  let L := logs q
  have x₁ : 1 ≤ x := by dsimp [x]; linarith only [hx]
  have x₀ : 0 ≤ x := zero_le_one.trans x₁
  have hL₀ : 0 ≤ L := zero_le_one.trans (one_le_logs (q:=q))
  have Np : 0 < (N:ℝ) := by exact_mod_cast hN
  have hH : (harmonic N:ℝ) ≤ L := (harmonic_le_one_add_log N).trans (by
    exact add_le_add (le_refl _) (Real.log_le_log Np (by exact_mod_cast hNq)))
  have hH₀ : (0:ℝ) ≤ harmonic N := by exact_mod_cast (harmonic_pos (Nat.ne_of_gt hN)).le
  have e := ThetaPrimitiveMomentAbsorption.absorb hx (Nat.cast_nonneg _) hD Np hn hn' hL₀ hL
  have short := ThetaShortPrimitiveFourth.bound (q:=q) N hN
  have d : ∑ χ∈good q, ‖shortSum N χ‖^4 ≤ (good q).card*A+
      (2*q.divisors.card*(N:ℝ)^2)*L^4 := by
    apply short.trans
    gcongr
    exact dA N
  have big := transfer (q:=q) hN hNq
  have sm : ∑ χ∈good q, ‖LFunction χ 1‖^4 ≤ 8*A*(good q).card+x^120 := by
    change _ ≤ 8*_+72*L^2*(2+4*(q:ℝ)*L/N+16*L^2) at big
    change 16*(q.divisors.card:ℝ)*(N:ℝ)^2*L^4+72*L^2*(2+4*x^128*L/N+16*L^2) ≤ x^120 at e
    rw [show x^128=(q:ℝ) from power q] at e
    linarith only [e,big,d]
  have budget : (q:ℝ)*x^120 ≤ (q.totient:ℝ)^2 := by
    calc
      _ = x^(128+120) := by rw [pow_add,show x^128=(q:ℝ) from power q]
      _ ≤ x^(126*2) := pow_le_pow_right₀ x₁ (by decide)
      _ = (x^126)^2 := pow_mul ..
      _ ≤ _ := pow_le_pow_left₀ (pow_nonneg x₀ _) hφ 2
  have c := mul_le_mul_of_nonneg_left (ThetaExactPrimitivePopulation.good_upper ho)
    (show 0 ≤ 8*A by positivity)
  have t := mul_le_mul_of_nonneg_left sm (Nat.cast_nonneg q)
  linarith only [c,t,budget]

#print axioms original
end
end Arxiv.«2501.03234».ThetaIndividualPrimitiveFourth
