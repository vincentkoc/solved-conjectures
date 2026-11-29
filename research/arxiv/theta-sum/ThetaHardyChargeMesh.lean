import ThetaHardyFullCharge
import ThetaHardyTotalLabelWeight

/-! A fixed finite multiplicative mesh controls the variation of the signed label count. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyChargeMesh
open ThetaHardyFullCharge ThetaHardyExtremeCutoff ThetaHardyWedgeCounts ThetaPrimitiveLayerMass
open ThetaOddHyperbolaCount (scale)
open ThetaHyperbolaDilation

lemma polarity_small (n : ℕ) (z : ℕ × ℕ) : |polarity n z|≤1 := by
  rw [polarity];split_ifs
  · norm_num
  · exact wave_small n z.2 z.1

lemma variation (n : ℕ) {A H B : ℕ} (ah : A≤H) (hb : H≤B) :
    |countCharge n H-countCharge n A|≤((labels B).card:ℝ)-(labels A).card := by
  unfold countCharge
  rw [←sum_sdiff (nested ah),add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  have r := sum_le_sum (s:=labels H \ labels A) (fun z _ => polarity_small n z)
  simp only [sum_const,nsmul_eq_mul,mul_one] at r
  apply r.trans
  have e := card_sdiff_add_card_eq_card (nested ah)
  have c := card_le_card (nested hb)
  apply (le_sub_iff_add_le).mpr
  exact_mod_cast (show (labels H \ labels A).card+(labels A).card≤(labels B).card by omega)

lemma at_multiple (j : ℕ) : Tendsto (fun M : ℕ => ((labels (j*M)).card:ℝ)/scale M) atTop
    (𝓝 ((2/π^2)*(j:ℝ))) := by
  by_cases hj : j=0
  · subst j;simp [labels]
  have jp := Nat.pos_of_ne_zero hj
  have ratio : Tendsto (fun M : ℕ => ((j*M:ℕ):ℝ)/M) atTop (𝓝 (j:ℝ)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with M h
    push_cast
    field_simp
  obtain ⟨G,S⟩ := dilation (Nat.cast_pos.mpr jp) tendsto_id ratio
  have r := (ThetaPrimitiveHyperbolaAsymptotic.normalized.comp G).mul S
  apply r.congr'
  filter_upwards [G.eventually_gt_atTop 0] with M hM
  exact div_mul_div_cancel₀ (scale_pos hM).ne'

theorem cells (K : ℕ) : ∀ᶠ M : ℕ in atTop,∀ j∈Iic K,
    ((labels ((j+1)*M)).card:ℝ)-(labels (j*M)).card≤ scale M := by
  have bound (j : ℕ) : ∀ᶠ M : ℕ in atTop,
      ((labels ((j+1)*M)).card:ℝ)-(labels (j*M)).card≤ scale M := by
    have Z := (at_multiple (j+1)).sub (at_multiple j)
    have E : (2/π^2)*((j+1:ℕ):ℝ)-(2/π^2)*(j:ℝ)=2/π^2 := by push_cast;ring
    rw [E] at Z
    have small : 2/π^2<1 := (div_lt_one (by positivity)).mpr (by nlinarith [pi_gt_three])
    filter_upwards [Z.eventually (gt_mem_nhds small),eventually_gt_atTop 0] with M h hM
    rw [←sub_div,div_lt_one (scale_pos hM)] at h
    exact h.le
  exact (Iic K).eventually_all.mpr (fun j _ => bound j)

theorem mesh (K : ℕ) : ∀ᶠ M : ℕ in atTop,∀ n H : ℕ,H≤K*M →
    |countCharge n H-countCharge n (H/M*M)|≤ scale M := by
  filter_upwards [cells K,eventually_gt_atTop 0] with M g m n H h
  have le : H/M≤K := (Nat.div_le_div_right h).trans_eq (Nat.mul_div_cancel K m)
  have up : H≤(H/M+1)*M := (Nat.lt_mul_div_succ H m).le.trans_eq (Nat.mul_comm ..)
  exact (variation n (Nat.div_mul_le_self H M) up).trans (g _ (mem_Iic.mpr le))

end Arxiv.«2501.03234».ThetaHardyChargeMesh
#print axioms Arxiv.«2501.03234».ThetaHardyChargeMesh.mesh
