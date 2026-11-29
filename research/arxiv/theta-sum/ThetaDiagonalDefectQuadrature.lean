import ThetaDiagonalThirdSign
import ThetaCotangentDefectPolynomial

/-! A finite-degree approximation to the third diagonal coefficient. -/
namespace Arxiv.«2501.03234».ThetaDiagonalDefectQuadrature
open Filter Set Finset Real MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile ThetaDiagonalOuterDeficit
open ThetaDiagonalThirdTerm
open scoped Topology
noncomputable section

def proxy (N : ℕ) (x : ℝ) := ThetaCotangentDefectPolynomial.model (x/2) N/π*multiple x
def integral (N : ℕ) := ∫ x in Ioi 0,proxy N x

theorem pointwise (N : ℕ) {x : ℝ} (hx : 0<x) :
    0≤proxy N x ∧ 0≤loss x-proxy N x ∧ loss x-proxy N x≤(1/4:ℝ)^N*loss x := by
  have hmul : 0≤ multiple x := tsum_nonneg (fun _ => kernel_nonneg (by positivity))
  by_cases h : 1≤x
  · have he : multiple x=0 := by simpa using (finite (N:=0) hx (by simpa using h))
    simp [proxy,loss,he]
  · have hz : 0<x/2 := by positivity
    have hb : x/2≤1/2 := by linarith only [lt_of_not_ge h]
    have hh := ThetaCotangentDefectPolynomial.uniform hz hb N
    have hp : 0≤ThetaCotangentDefectPolynomial.model (x/2) N := by
      unfold ThetaCotangentDefectPolynomial.model;apply sum_nonneg;intro r _
      apply mul_nonneg (by positivity)
      apply tsum_nonneg;intro j;unfold ThetaCotangentDefectSeries.base;positivity
    have he : L/x-kernel x=ThetaCotangentDefectSeries.defect (x/2)/π := by
      unfold L kernel ThetaCotangentDefectSeries.defect
      rw [min_eq_left (lt_of_not_ge h).le,show π*(x/2)=π*x/2 by ring]
      field_simp
    rw [loss,proxy,he]
    let a := multiple x/π
    have ha : 0≤a := div_nonneg hmul pi_pos.le
    have h₀ := mul_nonneg hh.1 ha
    have h₁ := mul_le_mul_of_nonneg_right hh.2 ha
    dsimp only [a] at h₀ h₁
    refine ⟨mul_nonneg (div_nonneg hp pi_pos.le) hmul,?_,?_⟩
    · exact h₀.trans_eq (by ring)
    · calc
        _ = (ThetaCotangentDefectSeries.defect (x/2)-ThetaCotangentDefectPolynomial.model (x/2) N)*(multiple x/π) := by ring
        _ ≤ _ := h₁
        _ = _ := by ring

theorem result (N : ℕ) :
    0≤ -nextConstant-integral N ∧ -nextConstant-integral N≤(1/4:ℝ)^N*(-nextConstant) := by
  obtain ⟨hi,he⟩ := ThetaDiagonalThirdSign.sign_identity
  have hm : ContinuousOn multiple (Ioi 0) := by
    have hc : ContinuousOn (fun x => allRows x-allRows (2*x)) (Ioi 0) := by
      intro x hx
      exact ((continuous_full hx).sub ((continuous_full (mul_pos (by norm_num) hx)).comp
        (continuousAt_const.mul continuousAt_id))).continuousWithinAt
    apply hc.congr;intro x hx
    linarith only [ThetaAllMultiplesProfile.expansion x hx]
  have hP : ContinuousOn (proxy N) (Ioi 0) := by
    unfold proxy ThetaCotangentDefectPolynomial.model
    fun_prop
  have hp : IntegrableOn (proxy N) (Ioi 0) := by
    apply hi.mono' (hP.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (pointwise N hx).1]
    linarith only [(pointwise N hx).2.1]
  have H := integral_mono_ae (hi.sub hp) (hi.const_mul ((1/4:ℝ)^N)) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    exact (pointwise N hx).2.2)
  have h₀ : 0≤∫ x in Ioi 0,loss x-proxy N x := setIntegral_nonneg measurableSet_Ioi (fun x hx => (pointwise N hx).2.1)
  change (∫ x in Ioi 0,loss x-proxy N x)≤∫ x in Ioi 0,(1/4:ℝ)^N*loss x at H
  rw [integral_sub hi hp,integral_const_mul] at H
  rw [integral_sub hi hp] at h₀
  simpa [integral,he] using And.intro h₀ H

#print axioms result
end
end Arxiv.«2501.03234».ThetaDiagonalDefectQuadrature
