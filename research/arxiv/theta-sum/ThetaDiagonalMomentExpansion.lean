import ThetaOddDilatedMoments

/-! Explicit convergent moments and a geometric tail for the third diagonal constant. -/
namespace Arxiv.«2501.03234».ThetaDiagonalMomentExpansion
open Real Set Finset Filter MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile ThetaDiagonalOuterDeficit
open ThetaOddDilatedMoments ThetaDiagonalThirdTerm
open scoped Topology
noncomputable section

def factor (r : ℕ) := 2*ThetaCotangentDefectPolynomial.coefficient r/((2:ℝ)^(2*r+1)*π)
def term (r : ℕ) := factor r*moment r*oddZeta r

theorem integrable_multiple (r : ℕ) : IntegrableOn (fun x : ℝ => x^(2*r+1)*multiple x) (Ioi 0) := by
  have hm : ContinuousOn multiple (Ioi 0) := by
    have hc : ContinuousOn (fun x => allRows x-allRows (2*x)) (Ioi 0) := by
      intro x hx
      exact ((continuous_full hx).sub ((continuous_full (mul_pos (by norm_num) hx)).comp
        (continuousAt_const.mul continuousAt_id))).continuousWithinAt
    apply hc.congr;intro x hx;linarith only [ThetaAllMultiplesProfile.expansion x hx]
  have hc := (continuousOn_id.pow (2*r+1)).mul hm
  apply (ThetaDiagonalThirdSign.sign_identity.1.const_mul (6/π)).mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hx' : 0<x := hx
  have hpos : 0≤ multiple x := tsum_nonneg (fun _ => kernel_nonneg (by positivity))
  change ‖x^(2*r+1)*multiple x‖≤6/π*loss x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx'.le _) hpos)]
  by_cases h : x≤1
  · let y := π*x/2
    have hy : 0<y := by dsimp [y];positivity
    have hy' : y≤π/2 := by dsimp [y];nlinarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
    have hD := (ThetaCotangentMomentBounds.comparison hy hy').1
    have he : L/x-kernel x=y⁻¹-cos y/sin y := by
      unfold kernel;rw [min_eq_left h];dsimp [L,y];rw [inv_div];ring
    have h₁ : x≤(6/π)*(L/x-kernel x) := by
      rw [he];apply le_trans _ (mul_le_mul_of_nonneg_left hD (by positivity : 0≤6/π))
      dsimp [y];field_simp;norm_num
    have h₂ : x^(2*r+1)≤x := by
      rw [pow_succ];exact mul_le_of_le_one_left hx'.le (pow_le_one₀ hx'.le h)
    unfold loss
    exact (mul_le_mul_of_nonneg_right (h₂.trans h₁) hpos).trans_eq (by ring)
  · have he : multiple x=0 := by simpa using (finite (N:=0) hx' (by simpa using (lt_of_not_ge h).le))
    simp [loss,he]

theorem finite (N : ℕ) : ThetaDiagonalDefectQuadrature.integral N=∑ r∈range N,term r := by
  have he (x : ℝ) : ThetaDiagonalDefectQuadrature.proxy N x =
      ∑ r∈range N,factor r*(x^(2*r+1)*multiple x) := by
    unfold ThetaDiagonalDefectQuadrature.proxy ThetaCotangentDefectPolynomial.model
    rw [Finset.sum_div,Finset.sum_mul]
    apply sum_congr rfl;intro r _
    dsimp [factor];rw [div_pow];ring
  unfold ThetaDiagonalDefectQuadrature.integral
  simp_rw [he]
  rw [integral_finsetSum _ (fun r _ => (integrable_multiple r).const_mul _)]
  apply sum_congr rfl;intro r _
  rw [integral_const_mul,sum_moment,term];ring

theorem geometric (N : ℕ) :
    0≤ -nextConstant-∑ r∈range N,term r ∧
    -nextConstant-∑ r∈range N,term r≤(1/4:ℝ)^N*(-nextConstant) := by
  simpa only [←finite] using ThetaDiagonalDefectQuadrature.result N

#print axioms finite
#print axioms geometric
end
end Arxiv.«2501.03234».ThetaDiagonalMomentExpansion
