import CrystalRelativeCounts

/-! A fourth-root error bound for the crystal count. The two smaller-parameter
families and the exponentially growing rows are counted without assuming uniqueness. -/

open Finset Real

namespace Arxiv.«1601.03081».CrystalFrequency

noncomputable def coverConstant : ℝ := 52 + 2*(20 / log 2 + 1)

theorem cover_estimate {N : ℕ} (hN : 1 ≤ N) :
    ((cover N).card : ℝ) ≤ coverConstant * (N : ℝ)^(1/4 : ℝ) := by
  let x : ℝ := N
  have h : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  have hp : 0 < x := by linarith
  let a := x^(1/4:ℝ)
  let b := x^(1/5:ℝ)
  let c := x^(1/20:ℝ)
  have a1 : 1≤a := one_le_rpow h (by norm_num)
  have b1 : 1≤b := one_le_rpow h (by norm_num)
  have c1 : 1≤c := one_le_rpow h (by norm_num)
  have bc : b*c=a := by dsimp [a,b,c]; rw [← rpow_add hp]; norm_num
  have log2pos := log_pos (by norm_num : (1:ℝ)<2)
  have logbound : log x ≤ 20*c := by
    have z := log_le_sub_one_of_pos (rpow_pos_of_pos hp (1/20:ℝ))
    rw [log_rpow hp] at z
    dsimp [c]
    linarith
  have logN : ((Nat.log 2 N : ℕ) : ℝ) ≤ (20/log 2)*c := by
    apply (natLog_le_logb N 2).trans
    rw [logb]
    change log x / log 2 ≤ _
    apply (div_le_iff₀ log2pos).mpr
    calc
      _ ≤ 20*c := logbound
      _ = _ := by field_simp
  have cut4 : (cut 4 N : ℝ) ≤ a := by
    simpa [cut,a,x,one_div] using Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) ((4:ℝ)⁻¹))
  have cut5 : (cut 5 N : ℝ) ≤ b := by
    simpa [cut,b,x,one_div] using Nat.floor_le (rpow_nonneg (Nat.cast_nonneg N) ((5:ℝ)⁻¹))
  have hleft : (cut 5 N : ℝ)+1 ≤ 2*b := by linarith
  have hright : (Nat.log 2 N : ℝ)+1 ≤ (20/log 2+1)*c := by linarith
  have product := mul_le_mul hleft hright (by positivity) (by linarith)
  have size := cover_card N
  have sz : ((cover N).card : ℝ) ≤ 50+((cut 4 N : ℝ)+1)+
      ((cut 5 N : ℝ)+1)*((Nat.log 2 N : ℝ)+1) := by exact_mod_cast size
  change _ ≤ coverConstant*a
  have compl : 2*b*((20/log 2+1)*c) = (2*(20/log 2+1))*a := by rw [← bc]; ring
  rw [compl] at product
  unfold coverConstant
  linarith

theorem crystal_asymptotic_error {N : ℕ} (hN : 1 ≤ N) :
    |((crystals N).card : ℝ) - ((N:ℝ)/4)^(1/3:ℝ)| ≤
        (coverConstant + 3)*(N:ℝ)^(1/4:ℝ) := by
  let t := (crystals N).card
  have x1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have p : 1 ≤ (N:ℝ)^(1/4:ℝ) := one_le_rpow x1 (by norm_num)
  have clo : 0 ≤ coverConstant := by unfold coverConstant; positivity
  have u := crystal_upper N
  have upper : (t : ℝ) ≤ (cut 3 (N/4) : ℝ)+1+((cover N).card : ℝ) := by exact_mod_cast u
  have cutle : (cut 3 (N/4) : ℝ) ≤ ((N:ℝ)/4)^(1/3:ℝ) := by
    apply le_trans (Nat.floor_le (rpow_nonneg (Nat.cast_nonneg (N/4)) _))
    simpa only [Nat.cast_ofNat, one_div] using Real.rpow_le_rpow (Nat.cast_nonneg (N/4))
      (Nat.cast_div_le (α := ℝ) (m := N) (n := 4)) (by positivity : 0 ≤ (3:ℝ)⁻¹)
  have cb : cubic t ≤ 4*(t+3)^3 := by dsimp [cubic,firstA,firstB]; nlinarith
  have nle : (N : ℝ) ≤ 4*((t : ℝ)+3)^3 := by exact_mod_cast (next_cubic N).le.trans cb
  have rle : ((N:ℝ)/4)^(1/3:ℝ) ≤ t+3 := by
    rw [one_div]
    apply (rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num)).mpr
    norm_num
    linarith
  apply abs_le.mpr
  constructor
  · have mul := mul_nonneg clo (show 0 ≤ (N:ℝ)^(1/4:ℝ) by positivity)
    change _ ≤ (t:ℝ) - _
    linarith only [rle,p,mul]
  · change (t:ℝ) - _ ≤ _
    linarith only [upper,cutle,cover_estimate hN,p]

#print axioms Arxiv.«1601.03081».CrystalFrequency.cover_estimate
#print axioms Arxiv.«1601.03081».CrystalFrequency.crystal_asymptotic_error

end Arxiv.«1601.03081».CrystalFrequency
