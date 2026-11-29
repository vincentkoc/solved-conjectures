import ThetaHardyProfilePole
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The constant Laurent coefficient of the random profile has an explicit deterministic shift. -/
noncomputable section
open Filter Topology Complex
namespace Arxiv.«2501.03234».ThetaHardyLaurentCoefficient
open ThetaProfiniteUnits ThetaHardyProfileMajorants ThetaHardyProfileContinuation ThetaHardyProfilePole
open ThetaHardyDiagonalContinuation ThetaHardyEndpointDenominators ThetaHardyHolomorphicRemainder

def factor (s : ℂ) := 1-(2:ℂ)^(-s)
def shift : ℝ := (Real.eulerMascheroniConstant+Real.log 2)/2
lemma factor_one : factor 1=1/2 := by norm_num [factor,Complex.cpow_neg_one]
lemma derivative : HasDerivAt factor (Complex.log 2/2) 1 := by
  have h := (((hasDerivAt_id (1:ℂ)).neg).const_cpow (c:=(2:ℂ)) (Or.inl (by norm_num))).const_sub 1
  change HasDerivAt (fun s : ℂ => 1-(2:ℂ)^(-s)) _ 1
  simpa only [Pi.neg_apply,id_eq,Complex.cpow_neg_one,neg_one_mul,mul_neg_one,neg_neg,div_eq_mul_inv,mul_comm] using h

theorem diagonal_finite : Tendsto (fun s : ℂ => diagonal s-1/(2*(s-1))) (𝓝[≠] 1) (𝓝 (shift:ℂ)) := by
  have h := ((derivative.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_riemannZeta_sub_one_div).add derivative.tendsto_slope
  rw [factor_one] at h
  have c : ((1/2:ℂ)*(Real.eulerMascheroniConstant:ℂ)+Complex.log 2/2)=(shift:ℂ) := by
    unfold shift
    push_cast
    rw [Complex.ofReal_log (by positivity : (0:ℝ) ≤ 2)]
    push_cast
    ring
  rw [← c]
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [product hs,slope_def_field,factor_one]
  change factor s*(riemannZeta s-1/(s-1))+(factor s-1/2)/(s-1)=factor s*riemannZeta s-1/(2*(s-1))
  field_simp [sub_ne_zero.mpr hs]
  ring

theorem coefficient {x : G} (hx : regular x) :
    Tendsto (fun s : ℂ => extended x s-1/(2*(s-1))) (𝓝[≠] 1) (𝓝 ((endpoint x+shift:ℝ):ℂ)) := by
  have h := ((analytic_part hx 1 one_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add diagonal_finite
  simp only [regularPart,sub_self,at_zero] at h
  simpa only [extended,regularPart,Complex.ofReal_add,add_sub_assoc] using h

#print axioms diagonal_finite
#print axioms coefficient
end Arxiv.«2501.03234».ThetaHardyLaurentCoefficient
