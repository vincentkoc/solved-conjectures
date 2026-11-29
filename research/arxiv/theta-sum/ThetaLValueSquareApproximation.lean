import ThetaShortPrimeDiagonal

/-! Quantitative mean-square approximation of L(1,χ)^2 before the prime diagonal cutoff. -/
namespace Arxiv.«2501.03234».ThetaLValueSquareApproximation
open Finset Filter Real DirichletCharacter ThetaLValueFourthTruncation ThetaConductorHarmonicTail
open ThetaPrimitiveMomentLower ThetaPrimitiveMomentScale
noncomputable section

theorem square {q : ℕ} [NeZero q] {N : ℕ} (hp : 0<N) (hq : N≤q) :
    2*(∑ χ∈good q,‖LFunction χ 1^2-shortSum N χ^2‖^2) ≤
      18*logs q^2*(2+4*q*logs q/N+16*logs q^2) := by
  let L := logs q
  have h₁ := one_le_logs (q:=q)
  have hpnt (χ : DirichletCharacter ℂ q) (hm : χ∈good q) :
      ‖LFunction χ 1^2-shortSum N χ^2‖^2 ≤ 9*L^2*‖LFunction χ 1-shortSum N χ‖^2 := by
    have ha := ThetaConductorDecay.lvalue_bound χ (ThetaOddCharacterMean.ne_one ((mem_good _).mp hm).1)
    have hb := short_bound χ hq
    have h : ‖LFunction χ 1+shortSum N χ‖ ≤ 3*L :=
      (norm_add_le ..).trans (by dsimp [L,logs] at *;linarith only [ha,hb,h₁])
    have e := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [sq_sub_sq,norm_mul,mul_pow]
    calc _ ≤ (3*L)^2*‖LFunction χ 1-shortSum N χ‖^2 := by gcongr
         _ = _ := by ring
  have H := sum_le_sum hpnt
  rw [←mul_sum] at H
  have hf := mul_le_mul_of_nonneg_left (square_error hp hq) (show 0 ≤ 9*L^2 by positivity)
  change _ ≤ 18*L^2*_
  linarith only [H,hf]

theorem budget : ∀ᶠ q : ℕ in atTop, ∀ [NeZero q],
    2*(cutoff q)^2<q ∧
    2*(∑ χ∈good q,‖LFunction χ 1^2-shortSum (cutoff q) χ^2‖^2) ≤ (scale q)^120 := by
  filter_upwards [parameters] with q hp
  intro inst
  obtain ⟨hx,hD,hL,hn,hn',hN,hNq,hφ⟩ := hp
  let x := scale q
  have hx₁ : 1 ≤ x := by dsimp [x];linarith only [hx]
  have hx₀ : 0 < x := zero_lt_one.trans_le hx₁
  have cap : (2:ℝ)*(cutoff q:ℝ)^2 < q := by
    calc
      _ ≤ 2*(x^16)^2 := by gcongr
      _ < x*(x^16)^2 := mul_lt_mul_of_pos_right (by dsimp [x];linarith only [hx]) (by positivity)
      _ = x^33 := by ring
      _ ≤ x^128 := pow_le_pow_right₀ hx₁ (by decide)
      _ = _ := power q
  refine ⟨by exact_mod_cast cap,?_⟩
  have h₀ := (zero_le_one.trans (one_le_logs (q:=q)))
  have abs := ThetaPrimitiveMomentAbsorption.absorb hx (show (0:ℝ)≤0 by rfl)
    (show (0:ℝ)≤(scale q)^2 by positivity) (Nat.cast_pos (α:=ℝ).mpr hN) hn hn' h₀ hL
  rw [power q] at abs
  simp only [mul_zero,zero_mul,zero_add] at abs
  apply (square hN hNq).trans
  apply le_trans _ abs
  gcongr;norm_num

#print axioms square
#print axioms budget
end
end Arxiv.«2501.03234».ThetaLValueSquareApproximation
