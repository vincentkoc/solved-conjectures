import Green51BinaryOmissionPairLaws

/-! # A relative upper bound for vacancy covariance in square cells -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Real

theorem single_cell_unit {p : ℝ} (lo : 0≤p) (hi : p≤1) :
    0≤ single_cell p ∧ single_cell p≤1 := by
  have hp : 0≤1-p^2 := by nlinarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  unfold single_cell
  exact ⟨sq_nonneg _,by nlinarith [mul_nonneg hp (sq_nonneg p)]⟩

theorem joint_cell_nonneg {p : ℝ} (lo : 0≤p) (hi : p≤1) : 0≤joint_cell p := by
  have h : 0≤1-p := sub_nonneg.mpr hi
  rw [show joint_cell p=(1-p)^4+4*p*(1-p)^3+2*p^2*(1-p)^2 by unfold joint_cell; ring]
  positivity

theorem relative_cell_bound {p : ℝ} (lo : 0≤p) (hi : p≤1/2) :
    joint_cell p≤(single_cell p)^2*Real.exp (16*p^3) := by
  have base : 3/4≤1-p^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1/2+p by linarith)]
  have floor : (1:ℝ)/4≤(single_cell p)^2 := by
    unfold single_cell
    calc _ ≤ ((3/4:ℝ)^2)^2 := by norm_num
         _ ≤ _ := by gcongr
  have diff : joint_cell p≤(single_cell p)^2+4*p^3 := by
    unfold joint_cell single_cell
    nlinarith only [mul_nonneg (sq_nonneg (p^2)) (sq_nonneg (p^2-2)),sq_nonneg (p^2)]
  calc _ ≤ (single_cell p)^2+4*p^3 := diff
       _ ≤ (single_cell p)^2*(1+16*p^3) := by
         nlinarith only [mul_nonneg (sub_nonneg.mpr floor) (pow_nonneg lo 3)]
       _ ≤ _ := by
         exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (16*p^3)]) (sq_nonneg _)

theorem aggregate_pair_bound {p : ℝ} (lo : 0≤p) (hi : p≤1/2) (k : ℕ) :
    (joint_cell p)^k-((single_cell p)^k)^2 ≤
      ((single_cell p)^k)^2*(Real.exp ((k:ℝ)*(16*p^3))-1) := by
  have h := pow_le_pow_left₀ (joint_cell_nonneg lo (by linarith)) (relative_cell_bound lo hi) k
  rw [mul_pow,←Real.exp_nat_mul] at h
  rw [show ((single_cell p)^2)^k=((single_cell p)^k)^2 from
    (pow_mul ..).symm.trans (by rw [Nat.mul_comm,pow_mul])] at h
  linarith

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.single_cell_unit
#print axioms Green51GrowingOmissionLaw.joint_cell_nonneg
#print axioms Green51GrowingOmissionLaw.relative_cell_bound
#print axioms Green51GrowingOmissionLaw.aggregate_pair_bound
