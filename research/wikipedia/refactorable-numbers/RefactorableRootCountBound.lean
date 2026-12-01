import RefactorableRootLogCount
import RefactorableHarmonicSum

/-! The critical exponent for the number of roots of refactorable squares. -/
namespace RefactorableNumber.SquareRootCount
open Finset Real

theorem root_count_bound : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 4 ≤ Y →
    ((roots Y).card:ℝ) ≤ C*Y/(log Y)^(1-(sqrt 3)⁻¹) := by
  let z : ℝ := (sqrt 3)⁻¹
  have sq : (1:ℝ) < sqrt 3 := lt_sqrt_of_sq_lt (by norm_num)
  have zp : 0 < z := inv_pos.mpr (by linarith)
  have small : z ≤ 1 := (inv_lt_one_of_one_lt₀ sq).le
  have bal : z^2=(3:ℝ)⁻¹ := by norm_num [z,inv_pow,Real.sq_sqrt]
  let E := exp (4*z+2*∑' n : ℕ,((n:ℝ)^2)⁻¹)
  let B := (2/z)*E*(3:ℝ)^z
  let A := 1+(log 4+4)
  have ep : 0 < E := exp_pos _
  have bp : 0 < B := by dsimp [B]; positivity
  have ap : 0 < A := by dsimp [A]; positivity
  refine ⟨A*B+2*log 3,by positivity,?_⟩
  intro Y large
  have yr : (4:ℝ) ≤ Y := by exact_mod_cast large
  have yp : 0 < (Y:ℝ) := by linarith
  have four : 1 ≤ log (4:ℝ) := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9]
  have lp : 1 ≤ log (Y:ℝ) := four.trans (log_le_log (by norm_num) yr)
  have grow : 1+log ((Y+1:ℕ):ℝ) ≤ 3*log (Y:ℝ) := by
    have h := log_le_log (x:=((Y+1:ℕ):ℝ)) (y:=(Y:ℝ)*Y) (by positivity) (by push_cast; nlinarith)
    rw [log_mul yp.ne' yp.ne'] at h
    linarith
  have power := rpow_le_rpow (x:=1+log ((Y+1:ℕ):ℝ)) (by positivity) grow zp.le
  rw [mul_rpow (by norm_num : 0 ≤ (3:ℝ)) (by linarith : 0 ≤ log (Y:ℝ))] at power
  have harm := harmonic_sum_bound zp.le small (N:=Y) (by omega)
  change _ ≤ E*_ at harm
  have res := residual_harmonic zp small bal Y
  have r : (∑ a ∈ Ioc 0 Y,residualWeight a/a) ≤ B*(log Y)^z := by
    apply (res.trans (mul_le_mul_of_nonneg_left (harm.trans (mul_le_mul_of_nonneg_left power ep.le))
      (by positivity))).trans_eq
    dsimp [B]; ring
  have main := root_logarithmic_count Y (by omega)
  change _ ≤ A*Y*_ + _ at main
  have one : 1 ≤ (log (Y:ℝ))^z := one_le_rpow lp zp.le
  have gap : (Y:ℝ)*(2*log 3) ≤ Y*(2*log 3)*(log (Y:ℝ))^z := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left one (show 0 ≤ (Y:ℝ)*(2*log 3) by positivity)
  have total := main.trans (add_le_add (mul_le_mul_of_nonneg_left r (mul_nonneg ap.le yp.le)) gap)
  have final : ((roots Y).card:ℝ)*log Y ≤ (A*B+2*log 3)*Y*(log Y)^z := by
    apply total.trans_eq; ring
  apply ((le_div_iff₀ (by linarith : 0 < log (Y:ℝ))).mpr final).trans_eq
  change _ = _ / (log (Y:ℝ))^(1-z)
  rw [rpow_sub (by linarith : 0 < log (Y:ℝ)),rpow_one]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

#print axioms RefactorableNumber.SquareRootCount.root_count_bound
end RefactorableNumber.SquareRootCount
