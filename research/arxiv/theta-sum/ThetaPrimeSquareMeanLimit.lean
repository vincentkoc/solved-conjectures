import ThetaLValueSquareApproximation

/-! Fixed Dirichlet polynomials approximate squared L-values in the prime-conductor quadratic mean. -/
namespace Arxiv.«2501.03234».ThetaPrimeSquareMeanLimit
open Finset Filter Real DirichletCharacter ThetaConductorHarmonicTail ThetaPrimitiveMomentLower
open ThetaPrimitiveMomentScale ThetaHarmonicProductGrid
noncomputable section

theorem scale_top : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/128)).comp tendsto_natCast_atTop_atTop

theorem cutoff_top : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (n:=16) (by decide)).comp scale_top)

theorem error {ε : ℝ} (hε : 0<ε) : ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    (scale p)^120 ≤ ε*(p.totient:ℝ) := by
  filter_upwards [scale_top.eventually_ge_atTop (max 1 (2/ε))] with p hs
  intro inst
  let x := scale p
  have hx : 1 ≤ x := (le_max_left ..).trans hs
  have hεx : 2 ≤ ε*x := by
    rw [mul_comm];exact (div_le_iff₀ hε).mp ((le_max_right ..).trans hs)
  have hlim : 2*x^120 ≤ ε*p := by
    calc
      _ ≤ (ε*x)*x^120 := mul_le_mul_of_nonneg_right hεx (pow_nonneg (zero_le_one.trans hx) _)
      _ = ε*x^121 := by ring
      _ ≤ ε*x^128 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) hε.le
      _ = _ := by rw [show x^128=(p:ℝ) from power p]
  have pr := Fact.out (p:=p.Prime)
  rw [Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
  have two : (2:ℝ) ≤ p := by exact_mod_cast pr.two_le
  change x^120 ≤ _
  nlinarith only [hlim,mul_le_mul_of_nonneg_left two hε.le]

theorem fixed {ε : ℝ} (hε : 0<ε) : ∀ᶠ M : ℕ in atTop, ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    2*(∑ χ∈good p,‖LFunction χ 1^2-shortSum M χ^2‖^2) ≤ ε*(p.totient:ℝ) := by
  obtain ⟨D,hD⟩ := ThetaShortPrimeDiagonal.converges
  have eu : 0<ε/8 := by positivity
  have ha := hD.eventually (Metric.ball_mem_nhds D eu)
  filter_upwards [ha,eventually_ge_atTop (1:ℕ)] with M hm hM
  filter_upwards [ThetaLValueSquareApproximation.budget,error eu,cutoff_top.eventually_ge_atTop M,
    cutoff_top.eventually ha] with p hb he hMN hN
  intro inst
  have ⟨hcap,hsmall⟩ := @hb inferInstance
  have H := ThetaShortPrimeDiagonal.square_gap (p:=p) hM hMN hcap
  have hu : diagonal (cutoff p)-diagonal M ≤ ε/4 := by
    have h₁ := (abs_lt.mp (show |diagonal (cutoff p)-D|<ε/8 from hN)).2
    have h₂ := (abs_lt.mp (show |diagonal M-D|<ε/8 from hm)).1
    linarith
  have H' := H.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  let L := fun χ : DirichletCharacter ℂ p => LFunction χ 1^2
  let B := fun χ : DirichletCharacter ℂ p => shortSum (cutoff p) χ^2
  let A := fun χ : DirichletCharacter ℂ p => shortSum M χ^2
  have pt (χ : DirichletCharacter ℂ p) (_ : χ∈good p) :
      ‖L χ-A χ‖^2 ≤ 2*‖L χ-B χ‖^2+2*‖B χ-A χ‖^2 := by
    have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub (L χ) (B χ) (A χ)) 2
    nlinarith only [e,sq_nonneg (‖L χ-B χ‖-‖B χ-A χ‖)]
  have F := sum_le_sum pt
  simp only [sum_add_distrib,←mul_sum] at F
  have E := hsmall.trans (@he inst)
  change 2*(∑ χ∈good p,‖L χ-B χ‖^2) ≤ _ at E
  change 2*(∑ χ∈good p,‖B χ-A χ‖^2) ≤ _ at H'
  change 2*(∑ χ∈good p,‖L χ-A χ‖^2) ≤ _
  nlinarith only [F,E,H',mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) p.totient)]

#print axioms error
#print axioms fixed
end
end Arxiv.«2501.03234».ThetaPrimeSquareMeanLimit
