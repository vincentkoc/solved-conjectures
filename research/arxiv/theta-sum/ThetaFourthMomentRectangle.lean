import ThetaFourthMomentDenominatorStrip
import ThetaRectanglePrimeBound

/-! A finite error bound for a rectangular rational sum at the original prime. -/
namespace Arxiv.«2501.03234».ThetaFourthMomentRectangle
open Real Filter ThetaArithmeticRectangle ThetaCotangentRectangle ThetaNondivisibleCone
open ThetaReciprocalCutoff ThetaHorizontalBlockMoment ThetaDivisibleDiagonal ThetaRectangleScales
noncomputable section

open ThetaRectanglePrimeBound (residual)
open ThetaFourthMomentDenominatorStrip (price)

theorem finite {p J K : ℕ} [Fact p.Prime] (hp : p%2=1) (jpos : 0<J) (hJ : J≤p/2) (hK : K≤p/2)
    {R : ℝ} (rpos : 0≤R) (sc : 6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤R^4*(J:ℝ)^3) :
    |residual p J K| ≤
       2*(harmonic (p/2):ℝ)*price p J R
       +4*(divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2/(2*K+1)+2*(J:ℝ)*K/p := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h₁ := ThetaFourthMomentDenominatorStrip.strip_error hp jpos hJ rpos sc
  have h₂ := strip_error hJ hK
  have h₃ := linear_error (Fact.out : p.Prime).pos hJ hK
  have H := ((abs_sub_le (offDiagonal p) (rectangle p J K) _).trans
    (add_le_add ((abs_sub_le _ (strip p J) _).trans (add_le_add h₁ h₂)) h₃))
  rw [ThetaRectanglePrimeBound.residual,S_eq_diagonal_add_offDiagonal hp,
    show (divisibleDiagonal p+offDiagonal p)/p-divisibleDiagonal p/p-8/π^2*(rational p J K:ℝ)
      =(offDiagonal p-(8*p/π^2)*(rational p J K:ℝ))/p by field_simp;ring,abs_div,abs_of_pos hp']
  apply (div_le_div_of_nonneg_right H hp'.le).trans_eq
  field_simp

#print axioms finite
end
end Arxiv.«2501.03234».ThetaFourthMomentRectangle
