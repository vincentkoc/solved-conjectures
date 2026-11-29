import ThetaDiagonalProfile
import ThetaDiagonalRowCancellation

/-! Integrable power bounds for the sampled diagonal defect. -/
namespace Arxiv.«2501.03234».ThetaDiagonalDefectBounds
open Set Finset Real ThetaDiagonalProfile ThetaDiagonalFiniteModel ThetaDivisibleDiagonal ThetaReciprocalCutoff
noncomputable section

theorem model_at {p u : ℕ} (hp : 0<p) (hu : 0<u) :
    model ((u:ℝ)/p)=(linearWeight p u)^2*main p u := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hu' : 0<(u:ℝ) := by exact_mod_cast hu
  unfold model main linearWeight
  rw [log_div hu'.ne' hp'.ne']
  field_simp
  <;> ring

private theorem large {x : ℝ} (hx : 1≤x) :
    |defect x|≤(4/π^2*(|c|+1))*x^(-(3/2:ℝ)) := by
  have hx' : 0<x := by linarith
  have hs : 1≤√x := by simpa using sqrt_le_sqrt hx
  have hlog := log_le_sub_one_of_pos (sqrt_pos.mpr hx')
  rw [log_sqrt hx'.le] at hlog
  have he : |c-log x/2|≤(|c|+1)*√x := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (by positivity [log_nonneg hx] : 0≤log x/2)]
    nlinarith only [hlog,mul_le_mul_of_nonneg_left hs (abs_nonneg c)]
  have hpow : (x^2)⁻¹*√x=x^(-(3/2:ℝ)) := by
    rw [sqrt_eq_rpow,←rpow_natCast x 2,←rpow_neg hx'.le,←rpow_add hx']
    norm_num
  unfold defect profile model
  rw [vanishes hx,zero_mul,zero_sub,abs_neg,abs_mul,abs_of_nonneg (by positivity : 0≤4/π^2/x^2)]
  apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
  rw [←hpow];ring

theorem sampled : ∃ A : ℝ,0<A ∧ ∀ p u : ℕ,0<p → 0<u → let x := (u:ℝ)/p
    |defect x|≤A*x^(-(1/2:ℝ)) ∧ (1≤x → |defect x|≤A*x^(-(3/2:ℝ))) := by
  obtain ⟨C,hC,H⟩ := ThetaDiagonalRowCancellation.uniform
  let B := 4/π^2*(|c|+1)
  have hB : 0<B := by dsimp [B];positivity
  let A := C+B+4
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro p u hp hu
  let x := (u:ℝ)/p
  let m := multiplierCount p u
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hu' : 0<(u:ℝ) := by exact_mod_cast hu
  have hx : 0<x := div_pos hu' hp'
  have hbig (h : 1≤x) := (large h).trans (mul_le_mul_of_nonneg_right (by dsimp [A,B];linarith only [hC] : B≤A) (rpow_nonneg hx.le _))
  refine ⟨?_,hbig⟩
  by_cases h : 1≤x
  · exact (hbig h).trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h (by norm_num)) hA.le)
  have hpu : u<p := by
    have hxu := (div_lt_one hp').mp (lt_of_not_ge h)
    exact_mod_cast hxu
  have hrow : |defect x|≤C+oddHarmonic m := by
    dsimp only [defect,x];rw [profile_at hu hpu,model_at hp hu];exact H p u hu hpu
  have hM := (ThetaMultipleHarmonicError.spacing hu hpu).2.2.1
  have hh : 2*(m:ℝ)*u≤p+u := by exact_mod_cast hM
  have hle : (m:ℝ)+1≤2*x⁻¹ := by
    dsimp [x];rw [inv_div,←mul_div_assoc,le_div_iff₀ hu']
    linarith only [hh,show (u:ℝ)≤p by exact_mod_cast hpu.le]
  let r := x⁻¹
  have hr : 1≤r := one_le_inv_iff₀.mpr ⟨hx,(lt_of_not_ge h).le⟩
  have hs : 1≤√r := by simpa using sqrt_le_sqrt hr
  have he : √r=x^(-(1/2:ℝ)) := by rw [sqrt_eq_rpow,inv_rpow hx.le,rpow_neg hx.le]
  have hlog := log_le_sub_one_of_pos (sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hr))
  rw [log_sqrt (zero_le_one.trans hr)] at hlog
  have hl := log_le_log (by positivity) hle
  change log ((m:ℝ)+1)≤log (2*r) at hl
  rw [log_mul (by norm_num) (lt_of_lt_of_le zero_lt_one hr).ne'] at hl
  have hlog2 := log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
  have hOH := (oddHarmonic_log m).2
  apply hrow.trans;rw [←he]
  dsimp [A]
  nlinarith only [hOH,hl,hlog,hlog2,hs,hB,mul_le_mul_of_nonneg_left hs (show 0≤C+B+3 by positivity)]

#print axioms sampled
end
end Arxiv.«2501.03234».ThetaDiagonalDefectBounds
