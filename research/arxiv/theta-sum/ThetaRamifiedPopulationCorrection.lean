import ThetaRamifiedCharacterMean
import ThetaExactPrimitivePopulation

/-! Normalization of the primitive odd family, including its finite local factors. -/
namespace Arxiv.«2501.03234».ThetaRamifiedPopulationCorrection
open Finset Filter Real ArithmeticFunction ThetaExactPrimitivePopulation ThetaRamifiedCharacterMean
open ThetaPrimitiveConductorCount ThetaPrimitiveMomentLower ThetaPrimitiveMomentScale
open scoped ArithmeticFunction.Moebius
noncomputable section

def correction (q : ℕ) := ∏ p∈q.primeFactors,localFactor q p

theorem difference {q : ℕ} (ho : Odd q) : |2*pop q-correction q|≤(q:ℝ)/(q.totient:ℝ)^2 := by
  letI : NeZero q := ⟨ho.pos.ne'⟩
  have φ : 0<(q.totient:ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ho.pos))
  have P : (q:ℝ)*prim q=correction q*(q.totient:ℝ)^2 := exact_product ho.pos
  have C := ThetaPrimitiveOddCount.exact_count ho
  have e : 2*pop q-correction q = -((q:ℝ)*((μ q:ℤ):ℝ))/(q.totient:ℝ)^2 := by
    unfold pop
    apply (eq_div_iff φ.ne').mpr
    rw [sub_mul,mul_assoc,div_mul_cancel₀ _ φ.ne',←P]
    linear_combination (q:ℝ)*C
  rw [e,abs_div,abs_neg,abs_mul,abs_of_nonneg (Nat.cast_nonneg q),abs_of_pos φ]
  apply div_le_div_of_nonneg_right _ φ.le
  have h : |((μ q:ℤ):ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=q)
  simpa using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q)

theorem original {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,Odd q → |2*pop q-correction q|≤ε := by
  filter_upwards [parameters,ThetaPrimeSquareMeanLimit.scale_top.eventually_ge_atTop (1/ε)] with q H h
  intro ho
  obtain ⟨hx,_,_,_,_,_,_,hφ⟩ := H
  let x := scale q
  have h₁ : 1≤x := by dsimp [x];linarith
  have h₀ : 0≤x := zero_le_one.trans h₁
  have a : 1≤ε*x := by rw [mul_comm];exact (div_le_iff₀ he).mp h
  have b := mul_le_mul_of_nonneg_right a (pow_nonneg h₀ 128)
  have c := pow_le_pow_right₀ h₁ (by decide : 129≤252)
  have d := pow_le_pow_left₀ (pow_nonneg h₀ 126) hφ 2
  have hh : x^252≤(q.totient:ℝ)^2 := by simpa only [←pow_mul] using d
  apply (difference ho).trans
  rw [div_le_iff₀ (sq_pos_of_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr ho.pos))),←power q]
  change x^128≤_
  exact (show x^128≤ε*x^129 by nlinarith only [b]).trans
    (mul_le_mul_of_nonneg_left (c.trans hh) he.le)

#print axioms difference
#print axioms original
end
end Arxiv.«2501.03234».ThetaRamifiedPopulationCorrection
