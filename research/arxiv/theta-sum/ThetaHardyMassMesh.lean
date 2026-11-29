import ThetaHardyChargeMesh

/-! The reciprocal weight of a single signed mesh error saves a full power of the cutoff. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMassMesh
open ThetaHardyFullCharge ThetaHardyExtremeCutoff ThetaHardyWedgeCounts ThetaPrimitiveLayerMass
open ThetaHardyChargeMesh ThetaOddHyperbolaCount

lemma variation {A H B M : ℕ} (m : 0<M) (ma : M≤A) (ah : A≤H) (hb : H≤B) (n : ℕ) :
    |massCharge n H-massCharge n A|≤(((labels B).card:ℝ)-(labels A).card)/M := by
  unfold massCharge
  rw [←sum_sdiff (nested ah),add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  have each (z : ℕ × ℕ) (hz : z∈labels H \ labels A) :
      |((z.1:ℝ)*z.2)⁻¹*polarity n z|≤(M:ℝ)⁻¹ := by
    obtain ⟨yes,no⟩ := mem_sdiff.mp hz
    obtain ⟨o,b,c,_⟩ := ThetaPrimitiveLayerMass.mem.mp yes
    have bigger : A<z.1*z.2 := lt_of_not_ge (fun h => no (ThetaPrimitiveLayerMass.mem.mpr ⟨o,b,c,h⟩))
    have v : (M:ℝ)≤(z.1:ℝ)*z.2 := by exact_mod_cast ma.trans bigger.le
    rw [abs_mul,abs_of_nonneg (by positivity : 0≤((z.1:ℝ)*z.2)⁻¹)]
    exact (mul_le_of_le_one_right (by positivity) (polarity_small n z)).trans
      (inv_anti₀ (Nat.cast_pos.mpr m) v)
  apply (sum_le_sum (s:=labels H \ labels A) each).trans
  rw [sum_const,nsmul_eq_mul,←div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (le_sub_iff_add_le).mpr
  have e := card_sdiff_add_card_eq_card (nested ah)
  have c := card_le_card (nested hb)
  exact_mod_cast (show (labels H \ labels A).card+(labels A).card≤(labels B).card by omega)

theorem mesh (K : ℕ) : ∀ᶠ M : ℕ in atTop,∀ n H : ℕ,M≤H → H≤K*M →
    |massCharge n H-massCharge n (H/M*M)|≤1+log M := by
  filter_upwards [cells K,eventually_gt_atTop 0] with M g m n H low hi
  have le : H/M≤K := (Nat.div_le_div_right hi).trans_eq (Nat.mul_div_cancel K m)
  have up : H≤(H/M+1)*M := (Nat.lt_mul_div_succ H m).le.trans_eq (Nat.mul_comm ..)
  have ml : M≤H/M*M := Nat.le_mul_of_pos_left _ (Nat.div_pos low m)
  apply (variation m ml (Nat.div_mul_le_self H M) up n).trans
  apply (div_le_div_of_nonneg_right (g _ (mem_Iic.mpr le)) (Nat.cast_nonneg M)).trans_eq
  unfold scale
  field_simp

end Arxiv.«2501.03234».ThetaHardyMassMesh
#print axioms Arxiv.«2501.03234».ThetaHardyMassMesh.mesh
