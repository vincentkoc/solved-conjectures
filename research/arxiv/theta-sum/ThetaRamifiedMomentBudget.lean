import ThetaPrimeSquareMeanLimit
import ThetaIndividualPrimitiveFourth

/-! The primitive odd population and the harmonic truncation error on arbitrary large odd conductors. -/
namespace Arxiv.«2501.03234».ThetaRamifiedMomentBudget
open Filter Real DirichletCharacter ThetaPrimitiveMomentLower ThetaPrimitiveMomentScale
open ThetaConductorHarmonicTail
noncomputable section

theorem population : ∀ᶠ q : ℕ in atTop,Odd q → scale q^123 ≤ ((good q).card:ℝ) := by
  filter_upwards [parameters,ThetaPrimitiveMomentBudget.relative] with q h R
  intro ho
  obtain ⟨hx,_,_,_,_,_,_,hφ⟩ := h
  let x := scale q
  have hx₀ : 0<x := by dsimp [x];linarith
  have e := (pow_le_pow_left₀ (pow_nonneg hx₀.le 126) hφ 2).trans (R ho).2
  have hq : (q:ℝ)=x^128 := (power q).symm
  have H : x^124 ≤ 8*((good q).card:ℝ) := by
    apply le_of_mul_le_mul_left (a:=x^128) _ (pow_pos hx₀ _)
    rw [hq] at e
    nlinarith only [e]
  have G := mul_le_mul_of_nonneg_right (show 8≤x by dsimp [x];linarith) (pow_nonneg hx₀.le 123)
  change x^123 ≤ _
  nlinarith only [G,H]

theorem relative {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,Odd q →
    scale q^120 ≤ ε*((good q).card:ℝ) := by
  filter_upwards [population,ThetaPrimeSquareMeanLimit.scale_top.eventually_ge_atTop (max 1 (1/ε))] with q h hx
  intro ho
  have hx₁ := (le_max_left ..).trans hx
  have H := (div_le_iff₀ he).mp ((le_max_right ..).trans hx)
  have G := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx₁ (by decide : 121≤123)) he.le
  have A := mul_le_mul_of_nonneg_right H (show 0≤ scale q^120 by positivity)
  nlinarith only [A,G,mul_le_mul_of_nonneg_left (h ho) he.le]

theorem error {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    ∑ χ∈good q,‖LFunction χ 1^2-shortSum (cutoff q) χ^2‖^2 ≤ ε*(good q).card := by
  filter_upwards [ThetaLValueSquareApproximation.budget,relative he] with q hb h
  intro inst ho
  linarith only [(@hb inst).2,h ho,mul_nonneg he.le (Nat.cast_nonneg (α:=ℝ) (good q).card)]

theorem fourth : ∃ B : ℝ,0<B ∧ ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    ∑ χ∈good q,‖LFunction χ 1‖^4 ≤ B*(good q).card := by
  obtain ⟨B,hB,H⟩ := ThetaIndividualPrimitiveFourth.original
  refine ⟨8*B,by positivity,?_⟩
  filter_upwards [H,ThetaPrimitiveMomentBudget.relative] with q H R
  intro inst ho
  apply le_of_mul_le_mul_left (a:=(q:ℝ)) _ (Nat.cast_pos.mpr ho.pos)
  nlinarith only [@H inst ho,mul_le_mul_of_nonneg_left (R ho).2 hB.le]

#print axioms population
#print axioms relative
#print axioms error
#print axioms fourth
end
end Arxiv.«2501.03234».ThetaRamifiedMomentBudget
