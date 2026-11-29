import ThetaSignedHardyPower

/-! Uniform signed rational model for the powered original rows. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyMellinApproximation
open ThetaHardyMomentCutoff ThetaSignedHardyPower ThetaSignedRowRemainder ThetaSignedExtremeSpectrum
open ThetaHardyExtremeCutoff ThetaExtremeHardyLabels ThetaPrimitiveHardyInjection
open ThetaDiagonal (sign)
open ThetaRowVariationLower (root)

def signedWeight (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) := (sign (slope p z.1 z.2) : ℝ)*weight z

lemma weight_le_one {H : ℕ} {z : ℕ × ℕ} (hz : z ∈ labels H) : weight z ≤ 1 := by
  obtain ⟨u,b⟩ := z
  have ha := spec.mp hz
  have hq : (1:ℝ) ≤ (u*b : ℕ) := by exact_mod_cast Nat.mul_pos ha.1.1 ha.2.1.1
  exact one_div_le_one_div_of_le (by norm_num) hq |>.trans (by norm_num)

lemma abs_weight (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) : |signedWeight p z|=weight z := by
  unfold signedWeight
  rw [abs_mul,abs_of_nonneg (weight_nonneg _)]
  unfold ThetaDiagonal.sign
  split_ifs <;> norm_num

lemma row_near {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    {z : ℕ × ℕ} (hz : z ∈ labels H) :
    |value p (rowIndex p z)-signedWeight p z| ≤ ((H : ℝ)+1)/p := by
  obtain ⟨u,b⟩ := z
  have hpr := (Fact.out : p.Prime)
  have hp₀ : (0:ℝ)<p := Nat.cast_pos.mpr hpr.pos
  obtain ⟨hu,hb,hou,hob,hc,hq⟩ := spec.mp hz
  have hHp := hH.2.1.trans_lt (Nat.sqrt_lt_self hpr.one_lt)
  have he := ThetaRationalRowApproximation.row_error hou hob hc hp (unit p u) (unit p b)
    (unit_coe hu.1 (hu.2.trans_lt hHp)) (unit_coe hb.1 (hb.2.trans_lt hHp))
  change |(ThetaRationalRows.row (slope p u b) : ℝ)-(p : ℝ)/(u*b : ℕ)| ≤ _ at he
  let a : ℝ := sign (slope p u b)
  have ha : |a|=1 := by unfold a ThetaDiagonal.sign;split_ifs <;> norm_num
  unfold value
  rw [source_value hp,Int.cast_mul]
  change |a*(ThetaRationalRows.row (slope p u b) : ℝ)/p-a*weight (u,b)| ≤ _
  rw [show a*(ThetaRationalRows.row (slope p u b) : ℝ)/p-a*weight (u,b)=
      a*((ThetaRationalRows.row (slope p u b) : ℝ)-(p : ℝ)/(u*b : ℕ))/p by
    unfold ThetaSignedExtremeSpectrum.weight;dsimp;field_simp,abs_div,abs_mul,ha,one_mul,abs_of_pos hp₀]
  exact div_le_div_of_nonneg_right (he.trans (by exact_mod_cast Nat.succ_le_succ hq)) hp₀.le

lemma powered {d : ℝ} (hd : 0≤d) (p : ℕ) [Fact p.Prime] (z : ℕ × ℕ) :
    tilt d (signedWeight p z) = (sign (slope p z.1 z.2) : ℝ)*(weight z)^(1+d) := by
  rw [tilt,abs_weight,signedWeight,add_comm,rpow_add_one' (weight_nonneg _) (by linarith : d+1≠0)]
  ring

theorem finite_bound {p H : ℕ} [Fact p.Prime] (hp : p%2=1) (hH : eligible p H)
    {d : ℝ} (hd : 0≤d) :
    |moment p d-model p H d| ≤ tail p H d + (1+d)*(H : ℝ)^2*((H : ℝ)+1)/p := by
  let R (h : ℕ) := tilt d (value p h)
  have h₁ : moment p d = (∑ h ∈ small p H, R h)+(∑ h ∈ extreme p H, R h) :=
    (sum_sdiff (filter_subset _ _) : _ = ∑ h ∈ evenRows p, R h).symm
  rw [h₁,add_sub_assoc]
  apply (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl (fun h _ => abs_tilt hd _)))
  · unfold model
    rw [exact_set hp hH,sum_image (injective hH),← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    have he : ∀ z ∈ labels H,
        |R (rowIndex p z)-(sign (slope p z.1 z.2) : ℝ)*weight z^(1+d)| ≤ (1+d)*(((H : ℝ)+1)/p) := by
      intro z hz
      rw [← powered hd]
      exact (lipschitz hd (unit_value (Fact.out : p.Prime).pos _) (by rw [abs_weight];exact weight_le_one hz)).trans
        (mul_le_mul_of_nonneg_left (row_near hp hH hz) (by linarith))
    have hcard : (labels H).card ≤ H*H := (card_le_card (filter_subset _ _)).trans (by simp)
    apply (sum_le_sum he).trans
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (H : ℝ)^2*((1+d)*((H+1)/p)) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by simpa [pow_two] using hcard : (labels H).card ≤ H^2)) (by positivity)
      _ = _ := by ring

theorem uniform {d : ℝ} (hd : 0<d) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, p%2=1 →
      |moment p d-@model p (root p) ⟨hp⟩ d|<ε := by
  have ht : Tendsto root atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : 0<(1:ℝ)/8)).comp tendsto_natCast_atTop_atTop)
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (1+d)).comp ht
  filter_upwards [growing,ht.eventually_ge_atTop 324,
    (vanishing hd).eventually (gt_mem_nhds (show 0<ε/2 by linarith)),
    hlim.eventually (gt_mem_nhds (show 0<ε/2 by linarith))] with p he hK hsmall hlarge hp ho
  let : Fact p.Prime := ⟨hp⟩
  let K := root p
  have hkp : (0 : ℝ)<K := Nat.cast_pos.mpr (by change 324≤K at hK;omega)
  have hpos : (0 : ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hfour := ThetaRowVariationLower.root_cap hK
  change 16*(ThetaRowLabelPacking.cap (2*K+1))^2 ≤ p at hfour
  unfold ThetaRowLabelPacking.cap at hfour
  have hsize : K^3*(K+1)≤p := by
    apply le_trans _ hfour
    nlinarith only [Nat.zero_le (K^6),Nat.zero_le (K^5),Nat.zero_le (K^4),
      Nat.zero_le (K^3),Nat.zero_le (K^2),Nat.zero_le K]
  have hh : (1+d)*(K : ℝ)^2*((K : ℝ)+1)/p ≤ (1+d)/K := by
    rw [div_le_div_iff₀ hpos hkp]
    have hs : (K : ℝ)^3*(K+1) ≤ p := by exact_mod_cast hsize
    nlinarith only [mul_le_mul_of_nonneg_left hs (by linarith : 0≤1+d)]
  change bound p d < ε/2 at hsmall
  change (1+d)/(K : ℝ)<ε/2 at hlarge
  linarith only [finite_bound ho he hd.le,small_rows ho hd,hh,hsmall,hlarge]

#print axioms uniform
#print axioms row_near
#print axioms finite_bound
end Arxiv.«2501.03234».ThetaHardyMellinApproximation
