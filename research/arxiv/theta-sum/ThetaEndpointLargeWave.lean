import ThetaAlignedKernelMass
import ThetaEndpointPrimeWindow

/-! At the square-root logarithmic prime scale no universal square-root bound holds for the short multipliers. -/
namespace Arxiv.«2501.03234».ThetaEndpointLargeWave
open Finset Filter Real ThetaSquarefreeEndpoint ThetaEndpointPrimeWindow ThetaPrimorialPrimeRows
open ThetaAlignedKernelMass ThetaHorizontalPositiveKernel ThetaAdditiveReciprocity ThetaShortDivisorEuler
noncomputable section

theorem detect {p n D A : ℕ} (hD : 0 < D) (hclass : p ≡ 1 [MOD modulus n (D^2)])
    (hA : 16 < A) (hc : A*D≤(divisorsTo n (D^2)).card) :
    ∃ j∈Ico 1 D, (A:ℝ)*D/8<‖horizontal p (D^2) (j:ℤ)‖ := by
  by_contra! h
  have H := upper (p:=p) (N:=D^2) (M:=D) (by positivity : 0≤(A:ℝ)*D/8) h
  have hm := (mass (M:=D) hclass).trans H
  have hc' : (A:ℝ)*D≤(good n (D^2) D).card+4*(D:ℝ) := by
    exact_mod_cast hc.trans (many n (D^2) D)
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have ha : (16:ℝ) < A := by exact_mod_cast hA
  rw [Nat.cast_pow] at hm
  nlinarith only [hm,mul_le_mul_of_nonneg_right hc' (sq_nonneg (D:ℝ)),
    mul_lt_mul_of_pos_right ha (pow_pos hd 3)]

theorem scale (A : ℕ) {C : ℝ} (hC : 0 < C) : ∀ᶠ a : ℕ in atTop,
    C*(log (length a:ℝ))^A ≤ (2:ℝ)^(steps a)/8 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ThetaHorizontalShellDecay.absorb
    (K:=8*C*4^A) (δ:=1) (by positivity) (by norm_num) (2*A))
  filter_upwards [sizes,eventually_ge_atTop J] with a hs ha
  let t := steps a
  have ht : 0 < t := Nat.two_pow_pos _
  have h₁ : a+1 ≤ t := Nat.lt_two_pow_self
  have h₁' : (a:ℝ)+1 ≤ t := by exact_mod_cast h₁
  have h₂ : 0 ≤ log (length a:ℝ) := by linarith only [hs.1]
  have hu := hs.2.1
  have he : (side a:ℝ)=32*((a:ℝ)+1)*t := by simp [t,side]
  rw [he] at hu
  have hx : log (length a:ℝ) ≤ 4*((t:ℝ)+1)^2 := by
    nlinarith only [hu,mul_le_mul_of_nonneg_right h₁' (Nat.cast_nonneg (α:=ℝ) t),Nat.cast_nonneg (α:=ℝ) t]
  have hh := hJ t (ha.trans (by omega))
  rw [rpow_one] at hh
  have hz := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂ hx A) hC.le
  rw [mul_pow,←pow_mul] at hz
  change C*_≤(2:ℝ)^t/8
  linarith only [hh,hz]

theorem horizontal_wave (hL : TenthPowerOne) (A : ℕ) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ a : ℕ in atTop,∃ p : ℕ,p.Prime ∧ p%8=1 ∧
      (length a)^2 < p ∧ 32*(log (length a:ℝ))^2 ≤ log p ∧ log p≤131072*(log (length a:ℝ))^2 ∧
      ∃ j∈Ico 1 (radius a), C*radius a*(log (length a:ℝ))^A<‖horizontal p (length a) (j:ℤ)‖ := by
  filter_upwards [select_prime hL,products,scale A hC,eventually_ge_atTop (5:ℕ)] with a hp hs hscale ha
  obtain ⟨p,hp,hclass,h8,hR,hl,hu⟩ := hp
  have hD : 0 < radius a := by unfold radius side steps;positivity
  have ht : 5 ≤ steps a := ha.trans (Nat.lt_two_pow_self (n:=a)).le
  have hA : 16<2^(steps a) := by exact lt_of_lt_of_le (by decide : 16<2^5) (Nat.pow_le_pow_right (by decide) ht)
  obtain ⟨j,hj,H⟩ := detect hD hclass hA hs.1
  refine ⟨p,hp,h8,hR,hl,hu,j,hj,lt_of_le_of_lt ?_ H⟩
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right hscale (Nat.cast_nonneg (α:=ℝ) (radius a))]

#print axioms detect
#print axioms scale
#print axioms horizontal_wave
end
end Arxiv.«2501.03234».ThetaEndpointLargeWave
