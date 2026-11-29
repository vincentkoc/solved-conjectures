import ThetaDiagonalFiniteModel

/-! The single-multiple range for the cotangent diagonal. -/
namespace Arxiv.«2501.03234».ThetaDiagonalSingleRow
open Real Finset ThetaDivisibleDiagonal ThetaCotangentTriangle ThetaReciprocalCutoff ThetaDiagonalFiniteModel
noncomputable section

theorem original {p u : ℕ} (hu : 0<u) (hup : u<p) (hpu : p<2*u) :
    |weight p u*(∑ k∈range (multiplierCount p u),weight p (u*(2*k+1)))-
      (linearWeight p u)^2*main p u|≤8+4*|c| := by
  have hp := hu.trans hup
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hu' : 0<(u:ℝ) := by exact_mod_cast hu
  have hr : (p:ℝ)/u≤2 := (div_le_iff₀ hu').mpr (by exact_mod_cast hpu.le)
  have hv : 1≤(p:ℝ)/u := (one_le_div hu').mpr (by exact_mod_cast hup.le)
  have hW : linearWeight p u≤2 := by
    unfold linearWeight
    rw [div_le_iff₀ (by positivity)]
    have hπ := mul_le_mul_of_nonneg_right (show (2:ℝ)≤π by linarith only [pi_gt_three]) hu'.le
    linarith only [hπ,show (p:ℝ)≤2*u by exact_mod_cast hpu.le]
  have hL₀ : 0≤linearWeight p u := by dsimp [linearWeight];positivity
  have hw := (weight_upper hu hup).trans hW
  have hw₀ := (weight_pos hu hup).le
  have hM : |main p u|≤1+|c| := by
    have hl := log_le_sub_one_of_pos (div_pos hp' hu')
    have h₁ : main p u=log ((p:ℝ)/u)/2+c := by dsimp [main];rw [log_div hp'.ne' hu'.ne']
    rw [h₁];apply (abs_add_le ..).trans
    rw [abs_of_nonneg (by positivity [log_nonneg hv] : 0≤log ((p:ℝ)/u)/2)]
    linarith only [hl,hr]
  have hm : multiplierCount p u=1 := by
    have ht := (Nat.div_lt_iff_lt_mul hu).mpr (by omega : p-1<2*u)
    have hlow := (ThetaMultipleHarmonicError.spacing hu hup).1
    unfold multiplierCount at *;omega
  rw [hm,sum_range_one];simp only [mul_zero,zero_add,mul_one]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (mul_nonneg hw₀ hw₀),abs_mul,abs_of_nonneg (sq_nonneg _)]
  have h := mul_le_mul (pow_le_pow_left₀ hL₀ hW 2) hM (abs_nonneg _) (by norm_num)
  nlinarith only [h,mul_self_le_mul_self hw₀ hw]

#print axioms original
end
end Arxiv.«2501.03234».ThetaDiagonalSingleRow
