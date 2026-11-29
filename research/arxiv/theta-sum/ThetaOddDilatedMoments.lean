import ThetaDiagonalDefectQuadrature

/-! The odd dilates factor the polynomial approximation into ordinary cotangent moments. -/
namespace Arxiv.«2501.03234».ThetaOddDilatedMoments
open Real Set Finset Filter MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile
open ThetaDiagonalOuterDeficit ThetaOuterCotangentMass
open scoped Topology
noncomputable section

def monomial (r : ℕ) (x : ℝ) := x^(2*r+1)*kernel x
def moment (r : ℕ) := ∫ x in Ioi 0,monomial r x
def oddZeta (r : ℕ) := ∑' j : ℕ,((u j)^(2*r+2))⁻¹
def dilated (r j : ℕ) (x : ℝ) := x^(2*r+1)*kernel (u j*x)

theorem integrable (r : ℕ) : IntegrableOn (monomial r) (Ioi 0) := by
  let b := (Set.Ioc (0:ℝ) 1).indicator (fun _ => L)
  have hL : 0<L := by dsimp [L];positivity
  have hI : Integrable b := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top))
  have hc : ContinuousOn (monomial r) (Ioi 0) := fun x hx =>
    ((continuousAt_id.pow _).mul (regular hx)).continuousWithinAt
  apply hI.integrableOn.mono' (hc.aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
  have hx' : 0<x := hx
  rw [Real.norm_eq_abs,monomial,abs_of_nonneg (mul_nonneg (pow_nonneg hx'.le _) (kernel_nonneg hx') : 0≤ monomial r x)]
  by_cases h : x≤1
  · dsimp [b];rw [indicator_of_mem (show x∈Set.Ioc 0 1 from ⟨hx',h⟩)]
    apply (mul_le_mul_of_nonneg_left (kernel_upper hx') (pow_nonneg hx'.le _)).trans
    rw [pow_succ,show x^(2*r)*x*(L/x)=x^(2*r)*L by field_simp]
    exact mul_le_of_le_one_left hL.le (pow_le_one₀ hx'.le h)
  · rw [vanishes (lt_of_not_ge h).le,mul_zero]
    exact Set.indicator_nonneg (fun _ _ => hL.le) _

theorem scale (r j : ℕ) : IntegrableOn (dilated r j) (Ioi 0) ∧
    (∫ x in Ioi 0,dilated r j x)=moment r*((u j)^(2*r+2))⁻¹ := by
  have hu : 0<u j := by dsimp [u];positivity
  have he : dilated r j=fun x => ((u j)^(2*r+1))⁻¹*monomial r (u j*x) := by
    funext x;unfold dilated monomial;rw [mul_pow];field_simp
  have hi : IntegrableOn (fun x => monomial r (u j*x)) (Ioi 0) := by
    apply (integrableOn_Ioi_comp_mul_left_iff (monomial r) 0 hu).mpr;simpa using integrable r
  rw [he];refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_comp_mul_left_Ioi _ _ hu,mul_zero,smul_eq_mul]
  change ((u j)^(2*r+1))⁻¹*((u j)⁻¹*moment r)=_
  rw [show 2*r+2=(2*r+1)+1 by omega,pow_succ,mul_inv_rev];ring

theorem sum_moment (r : ℕ) :
    (∫ x in Ioi 0,x^(2*r+1)*multiple x)=moment r*oddZeta r := by
  have hz : Summable (fun j : ℕ => ((u j)^(2*r+2))⁻¹) := by
    apply Summable.of_nonneg_of_le (fun j => by dsimp [u];positivity) _ ThetaDivisibleDiagonal.odd_reciprocal_square.summable
    intro j
    have h₁ : 1≤u j := by dsimp [u];linarith only [Nat.cast_nonneg j (α:=ℝ)]
    have hp : 0<(u j)^2 := by positivity [zero_lt_one.trans_le h₁]
    exact inv_anti₀ hp (pow_le_pow_right₀ h₁ (by omega))
  have hnorm (j : ℕ) : (∫ x in Ioi 0,‖dilated r j x‖)=(∫ x in Ioi 0,dilated r j x) := by
    apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
    have hx' : 0<x := hx
    have hu : 0<u j := by dsimp [u];positivity
    exact Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx'.le _) (kernel_nonneg (mul_pos hu hx')))
  have hs : Summable (fun j : ℕ => ∫ x in Ioi 0,‖dilated r j x‖) := by
    apply (hz.mul_left (moment r)).congr;intro j;rw [hnorm,(scale r j).2]
  have H := hasSum_integral_of_summable_integral_norm (fun j => (scale r j).1) hs
  have hm : (fun x : ℝ => ∑' j : ℕ,dilated r j x)=(fun x => x^(2*r+1)*multiple x) := by
    funext x;dsimp [dilated,multiple,u];rw [tsum_mul_left]
  rw [←hm,←H.tsum_eq]
  simp_rw [(scale r _).2]
  rw [tsum_mul_left,oddZeta]

#print axioms integrable
#print axioms scale
#print axioms sum_moment
end
end Arxiv.«2501.03234».ThetaOddDilatedMoments
