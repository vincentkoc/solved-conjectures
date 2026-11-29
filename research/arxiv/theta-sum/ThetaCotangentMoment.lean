import ThetaRegularCotangentMesh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The first moment of the compactly cut cotangent weight. -/
namespace Arxiv.«2501.03234».ThetaCotangentMoment
open MeasureTheory Set Real intervalIntegral ThetaRegularCotangentMesh ThetaCenteredQuadrature
open scoped Interval Topology
noncomputable section

theorem integral : (∫ x in 0..(π/2),x*(cos x/sin x))=π/2*log 2 := by
  let a := π/2
  let I := uIcc 0 a
  have ha : 0<a := by dsimp [a];positivity
  have hset : I=Icc 0 a := uIcc_of_le ha.le
  have hreg (t : ℝ) (ht : t∈I) : ContDiffAt ℝ 3 F t := by
    rw [hset] at ht
    apply regularity ⟨ht.1,ht.2.trans ?_⟩
    dsimp [a];linarith only [pi_pos]
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_uIcc ha.ne
  have hF : ContDiffOn ℝ 3 F I := fun t ht => (hreg t ht).contDiffWithinAt
  have hD : ContinuousOn (deriv F) I := by
    apply (hF.continuousOn_iteratedDerivWithin (m:=1) (by norm_num) hu).congr
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hreg t ht).of_le (by norm_num)) ht,iteratedDeriv_one]
  have hd (x : ℝ) (hx : x∈I) : HasDerivAt F (deriv F x) x :=
    ((hreg x hx).differentiableAt (by norm_num)).hasDerivAt
  have hp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a:=0) (b:=a)
    (u:=fun x => x) (u':=fun _ => (1:ℝ)) (v:=F) (v':=deriv F)
    (fun x _ => hasDerivAt_id x) hd (continuous_const.intervalIntegrable 0 a) hD.intervalIntegrable
  simp only [zero_mul,sub_zero,one_mul] at hp
  have he : (∫ x in 0..a,x*(cos x/sin x))=∫ x in 0..a,1+x*deriv F x := by
    rw [intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_of_le ha.le]
    apply setIntegral_congr_fun measurableSet_Ioc;intro x hx
    change x*(cos x/sin x)=1+x*deriv F x
    rw [derivative ⟨hx.1,hx.2.trans_lt (by dsimp [a];linarith only [pi_pos])⟩]
    dsimp [g];field_simp [hx.1.ne'] <;> ring
  have hFint : (∫ x in 0..a,F x)= (∫ x in 0..a,log (sin x))-(∫ x in 0..a,log x) := by
    have hs : IntervalIntegrable (fun x : ℝ => log (sin x)) volume 0 a := intervalIntegrable_log_sin
    rw [←intervalIntegral.integral_sub hs intervalIntegrable_log']
    apply intervalIntegral.integral_congr;intro x hx
    change x∈I at hx
    rw [hset] at hx
    rcases eq_or_lt_of_le hx.1 with h|h
    · subst x;simp [F]
    · have hh := sin_pos_of_pos_of_lt_pi h (hx.2.trans_lt (by dsimp [a];linarith only [pi_pos]))
      rw [F,sinc_of_ne_zero h.ne',log_div hh.ne' h.ne']
  have hp' : IntervalIntegrable (fun x : ℝ => x*deriv F x) volume 0 a := (continuousOn_id.mul hD).intervalIntegrable
  rw [he,intervalIntegral.integral_add (f:=fun _ : ℝ => (1:ℝ)) (continuous_const.intervalIntegrable 0 a)
    hp',intervalIntegral.integral_const,hp,hFint]
  dsimp [a,F]
  rw [integral_log_sin_zero_pi_div_two,integral_log_from_zero,sinc_of_ne_zero ha.ne',
    sin_pi_div_two,one_div,log_inv]
  simp only [sub_zero,smul_eq_mul,mul_one];ring

#print axioms integral
end
end Arxiv.«2501.03234».ThetaCotangentMoment
