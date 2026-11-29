import ThetaCotangentMoment
import ThetaAllMultiplesProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Pointwise bounds for the cotangent defect and its dilated first moment. -/
namespace Arxiv.«2501.03234».ThetaCotangentMomentBounds
open Real Finset Set Filter MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile
open scoped Topology Interval
noncomputable section

theorem comparison {y : ℝ} (hy : 0<y) (hy' : y≤π/2) :
    y/3≤y⁻¹-cos y/sin y ∧ y⁻¹-cos y/sin y≤y/2 := by
  let F := fun t : ℝ => (1-t^2/3)*sin t-t*cos t
  let g := fun t : ℝ => t/3*(sin t-t*cos t)
  have hF (t : ℝ) : HasDerivAt F (g t) t := by
    have h := (((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id t).pow 2).div_const 3)).mul
      (hasDerivAt_sin t)).sub ((hasDerivAt_id t).mul (hasDerivAt_cos t))
    convert h using 1 <;> first | rfl | (simp [F,g,Pi.sub_apply,Pi.mul_apply,id_eq];ring)
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope F g hy (fun a _ => (hF a).continuousAt.continuousWithinAt) (fun t _ => hF t)
  have htπ := ht.2.trans_le hy'
  have hc := cos_pos_of_mem_Ioo (x:=t) ⟨by linarith only [ht.1,pi_pos],htπ⟩
  have htan := le_tan ht.1.le htπ
  rw [tan_eq_sin_div_cos,le_div_iff₀ hc] at htan
  have hg : 0≤g t := mul_nonneg (div_nonneg ht.1.le (by norm_num)) (sub_nonneg.mpr htan)
  have h0 : F 0=0 := by simp [F]
  rw [h0,sub_zero,sub_zero] at he
  have hfy : 0≤F y := by rw [he] at hg;have hh := (le_div_iff₀ hy).mp hg;simpa using hh
  have hs := sin_pos_of_pos_of_lt_pi hy (hy'.trans_lt (by linarith only [pi_pos]))
  have hcos := cos_nonneg_of_mem_Icc ⟨by linarith only [hy,pi_pos],hy'⟩
  constructor
  · rw [inv_eq_one_div,le_sub_iff_add_le]
    dsimp [F] at hfy
    field_simp;nlinarith only [hfy]
  · have hh := div_le_div_of_nonneg_left hcos hs (sin_le hy.le)
    apply (sub_le_sub_left hh _).trans
    rw [inv_eq_one_div,←sub_div,div_le_iff₀ hy]
    nlinarith only [one_sub_sq_div_two_le_cos (x:=y)]

theorem scaled_moment {a : ℝ} (ha : 0<a) :
    (∫ x in 0..(1/a),(π*x/2)*kernel (a*x))=log 2/a^2 := by
  let b := π*a/2
  have hb : 0<b := by dsimp [b];positivity
  let f := fun t : ℝ => t*(cos t/sin t)
  have he : (∫ x in 0..(1/a),(π*x/2)*kernel (a*x))=(1/a)*(∫ x in 0..(1/a),f (b*x)) := by
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr;intro x hx
    rw [uIcc_of_le (by positivity : 0≤1/a)] at hx
    have hcond : a*x≤1 := (mul_comm a x).trans_le ((le_div_iff₀ ha).mp hx.2)
    change π*x/2*kernel (a*x)=1/a*f (b*x)
    unfold kernel;rw [min_eq_left hcond]
    have hz : π*(a*x)/2=b*x := by dsimp [b];ring
    rw [hz];dsimp only [f]
    dsimp [b];field_simp
  rw [he,intervalIntegral.integral_comp_mul_left _ hb.ne',mul_zero,show b*(1/a)=π/2 by dsimp [b];field_simp]
  change 1/a*(b⁻¹ • (∫ t in 0..(π/2),t*(cos t/sin t)))=log 2/a^2
  rw [ThetaCotangentMoment.integral,smul_eq_mul];dsimp [b];field_simp

#print axioms comparison
#print axioms scaled_moment
end
end Arxiv.«2501.03234».ThetaCotangentMomentBounds
