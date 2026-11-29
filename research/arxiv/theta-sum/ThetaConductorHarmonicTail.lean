import ThetaHarmonicCollisions
import ThetaCharacterPolynomialEnergy

/-! Mean-square truncation error at one, uniform in the modulus and in subsets of characters. -/
namespace Arxiv.«2501.03234».ThetaConductorHarmonicTail
open Finset Complex DirichletCharacter ThetaHarmonicCollisions ThetaCharacterPolynomialEnergy
noncomputable section
variable {q : ℕ} [NeZero q]
local notation "Char" => DirichletCharacter ℂ q

def shortSum (N : ℕ) (χ : Char) := ∑ n∈range N,χ (n:ZMod q)/(n:ℂ)

theorem polynomial {N K : ℕ} (hN : 0 < N) (hNK : N≤K) :
    ∑ χ : Char,‖shortSum K χ-shortSum N χ‖^2≤
      q.totient*((harmonic K:ℝ)/N+2*(harmonic K:ℝ)^2/q) := by
  let s := Ico N K
  have h (χ : Char) : shortSum K χ-shortSum N χ=∑ n∈s,(coeff n:ℂ)*χ (n:ZMod q) := by
    unfold shortSum;rw [←sum_range_add_sum_Ico _ hNK,add_sub_cancel_left]
    simp [s,coeff,div_eq_inv_mul]
  simp_rw [h]
  have e := identity (univ : Finset Char) s (fun n : ℕ => n) coeff
  rw [e]
  calc _ ≤ ∑ n∈s,∑ m∈s,(q.totient:ℝ)*(if n%q=m%q then coeff n*coeff m else 0) := by
          apply sum_le_sum;intro n _;apply sum_le_sum;intro m _
          have hn : 0≤coeff n*coeff m := by unfold coeff;positivity
          exact (mul_le_mul_of_nonneg_left (full (q:=q) n m) hn).trans_eq (by split_ifs <;> ring)
       _ ≤ _ := by
          simp only [←mul_sum]
          exact mul_le_mul_of_nonneg_left (finite (NeZero.pos q) hN s (Subset.rfl)) (by positivity)

theorem mean_square (C : Finset Char) (hC : ∀ χ∈C,χ≠1) {N K : ℕ} (hN : 0 < N) (hNK : N≤K) :
    ∑ χ∈C,‖LFunction χ 1-shortSum N χ‖^2 ≤
      2*C.card*((q:ℝ)/K)^2+2*q.totient*((harmonic K:ℝ)/N+2*(harmonic K:ℝ)^2/q) := by
  have hh (χ : Char) (hχ : χ∈C) : ‖LFunction χ 1-shortSum N χ‖^2≤
      2*((q:ℝ)/K)^2+2*‖shortSum K χ-shortSum N χ‖^2 := by
    have ha := ThetaCharacterHarmonicLimit.harmonic_error χ (hC χ hχ) (hN.trans_le hNK)
    change ‖LFunction χ 1-shortSum K χ‖≤_ at ha
    have hb := (norm_sub_le_norm_sub_add_norm_sub (LFunction χ 1) (shortSum K χ) (shortSum N χ)).trans
      (add_le_add ha (le_refl _))
    have hc := pow_le_pow_left₀ (norm_nonneg _) hb 2
    nlinarith only [hc,sq_nonneg ((q:ℝ)/K-‖shortSum K χ-shortSum N χ‖)]
  have bound := sum_le_sum hh
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at bound
  have H := (sum_le_sum_of_subset_of_nonneg (f:=fun χ : Char => ‖shortSum K χ-shortSum N χ‖^2)
    (subset_univ C) (by intros;positivity)).trans (polynomial (q:=q) hN hNK)
  simp only [←mul_sum] at bound
  linarith only [bound,H]

#print axioms polynomial
#print axioms mean_square
end
end Arxiv.«2501.03234».ThetaConductorHarmonicTail
