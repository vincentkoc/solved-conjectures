import ThetaHardyMassMesh

/-! A mesh starting at a large multiple of its spacing gives arbitrarily small logarithmic error. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardySignedTailMesh
open ThetaHardyMassMesh ThetaHardyFullCharge ThetaHardyChargeMesh ThetaOddHyperbolaCount

def axisWeight (H : ℕ) := axis H (fun u => (u:ℝ)⁻¹)

lemma axis_diff {A H M : ℕ} (m : 0<M) (low : M≤A) (ah : A≤H) (hi : H≤A+M) :
    |axisWeight H-axisWeight A|≤1 := by
  let f (i : ℕ) : ℝ := if (i+1)%2=1 then ((i+1:ℕ):ℝ)⁻¹ else 0
  have split := sum_range_add_sum_Ico f ah
  change |(∑ i∈range H,f i)-(∑ i∈range A,f i)|≤1
  rw [←split,add_sub_cancel_left]
  apply (abs_sum_le_sum_abs ..).trans
  have row (i) (mem : i∈Ico A H) : |f i|≤(M:ℝ)⁻¹ := by
    have small := low.trans (mem_Ico.mp mem).1
    unfold f
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Nat.cast_pos.mpr m) (by exact_mod_cast (show M≤ i+1 by omega))
    · rw [abs_zero];positivity
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,←div_eq_mul_inv,div_le_one (Nat.cast_pos.mpr m)]
  exact_mod_cast (show H-A≤M by omega)

theorem centered (J K : ℕ) (jpos : 0<J) : ∀ᶠ M : ℕ in atTop,∀ n H : ℕ,J*M≤H → H≤K*M →
    |ThetaHardyLabelMoment.weighted H H n-ThetaHardyLabelMoment.weighted (H/M*M) (H/M*M) n|≤
      (1+log M)/J+1 := by
  filter_upwards [cells K,eventually_gt_atTop 0] with M cell m n H lo hi
  let A := H/M*M
  let B := (H/M+1)*M
  have jm : 0<J*M := Nat.mul_pos jpos m
  have ja := (Nat.le_div_iff_mul_le m).mpr lo
  have top := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K m)
  have jl : J*M≤A := Nat.mul_le_mul_right M ja
  have ml : M≤A := (Nat.le_mul_of_pos_left M jpos).trans jl
  have ah : A≤H := Nat.div_mul_le_self H M
  have hb : H≤B := (Nat.lt_mul_div_succ H m).le.trans_eq (Nat.mul_comm ..)
  have v := variation jm jl ah hb n
  have q := (div_le_div_of_nonneg_right (cell _ (mem_Iic.mpr top)) (Nat.cast_nonneg (J*M)))
  have size : |massCharge n H-massCharge n A|≤(1+log M)/J := by
    apply (v.trans q).trans_eq
    unfold scale
    push_cast
    field_simp
  have ax := axis_diff m ml ah (show H≤A+M by simpa [A,B,Nat.succ_mul] using hb)
  have eq (k : ℕ) : ThetaHardyLabelMoment.weighted k k n=massCharge n k-axisWeight k := by
    rw [mass_eq];unfold axisWeight;ring
  rw [eq,eq,show (massCharge n H-axisWeight H)-(massCharge n A-axisWeight A)=
    (massCharge n H-massCharge n A)-(axisWeight H-axisWeight A) by ring]
  exact (abs_sub _ _).trans (add_le_add size ax)

end Arxiv.«2501.03234».ThetaHardySignedTailMesh
#print axioms Arxiv.«2501.03234».ThetaHardySignedTailMesh.centered
