import ThetaHardySimultaneousRecovery
import ThetaHardySpacingRisk

/-! Uniform all-order bounds for the actual limiting classwise prime mean-square risks, including the original all-prime statistic. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyUniformPrimeRisk
open ThetaHardySimultaneousRecovery ThetaHardySpacingRisk ThetaHardyDegreeSpacing ThetaHardyEndpointRows
open ThetaHardyEndpointDenominators ThetaHardyEndpointPrimeSquares ThetaHardyBinomialSamples ThetaHardyBinomialResidual
open ThetaHardyBinomialCutoffs ThetaHardyMellinPrimeEndpoint ThetaNaturalPrimeMeans ThetaProfiniteUnits

lemma square_from_cube {A : G → ℝ} (hp : ∀ x,0≤A x) (hi : Integrable (fun x => A x^3) haar)
    {Y : H} {u : ℝ} (H : ∀ᵐ x ∂haar,|Y x|≤A x*u) :
    ‖Y‖^2≤(∫ x,1+A x^3 ∂haar)*u^2 := by
  rw [←haar_square,←integral_mul_const]
  apply integral_mono_ae (Lp.memLp Y).integrable_sq (((integrable_const (1:ℝ)).add hi).mul_const _)
  filter_upwards [H] with x hx
  have Z := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs,mul_pow] at Z
  have a : A x^2≤1+A x^3 := by
    by_cases h : A x≤1
    · linarith only [pow_le_one₀ (hp x) h (n:=2),pow_nonneg (hp x) 3]
    · have := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg (A x))
      nlinarith only [this]
  exact Z.trans (mul_le_mul_of_nonneg_right a (sq_nonneg _))

theorem classes (hAP : ProgressionMangoldt) (r : ℕ) (hr : 0<r) : ∃ C : ℝ,0<C ∧
    ∀ k : ℕ,r≤k → ∀ d : ℝ,0<d → ∀ q c : ℕ,0<q → c<q → c.Coprime q →
      risk q c k d≤q.totient*(C*spacing k d^(2*r)) := by
  let b : ℝ := 1/100
  obtain ⟨A,hp,hi,H⟩ := simultaneous (b:=b) (by norm_num [b]) (by norm_num [b,ThetaHardyEndpointPowerSaving.saving])
  let B := ∫ x,1+A x^3 ∂haar
  have bp : 0≤B := integral_nonneg (fun x => add_nonneg zero_le_one (pow_nonneg (hp x) _))
  refine ⟨(B+1)*constant b r^2,mul_pos (by linarith) (sq_pos_of_pos (const_pos hr b)),?_⟩
  intro k hk d hd q c hq hc hu
  let u : ℝ := constant b r*spacing k d^r
  have E : ∀ᵐ x ∂haar,|(endpoint-predictor k hd) x|≤A x*u := by
    filter_upwards [H,Lp.coeFn_sub endpoint (predictor k hd),predictor_ae k hd] with x hx hs hm
    rw [hs,Pi.sub_apply,hm,abs_sub_comm]
    exact (hx r k hr hk d hd).trans_eq (mul_assoc ..)
  rw [(formula hAP hq hc hu k hd).2]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_mask q c _) 2).trans
  apply (square_from_cube hp hi E).trans
  change B*(constant b r*spacing k d^r)^2≤_
  rw [mul_pow,←pow_mul,Nat.mul_comm r 2]
  rw [mul_assoc (B+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg hd.le (ThetaHardyUniformLoss.log_pos_at (hr.trans_le hk)).le) _))

#print axioms square_from_cube
#print axioms classes
end Arxiv.«2501.03234».ThetaHardyUniformPrimeRisk
