import ThetaPrefixWeightedRegularity

/-! A width bound for the branches interlaced behind the neutral one. -/
noncomputable section
open Set Filter Topology
namespace Arxiv.«2501.03234».ThetaPrefixEndpointDefect
open ThetaPrefixInterlacing ThetaPrefixNeutralBranch ThetaPrefixCellIntegral ThetaPrefixWeightedRegularity

def constant : ℝ := 6*(∑' n : ℕ, majorant n) + 1

theorem constant_ge : 1 ≤ constant := by
  have h : 0 ≤ ∑' n : ℕ, majorant n := tsum_nonneg fun n => sq_nonneg _
  unfold constant
  linarith

private lemma shift_bound (k n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    right (density k) n x - left (density k) (n+1) x ≤
      ((3*(k : ℝ)+2)*(2*(1-x)))*majorant n := by
  let a : ℝ := 2*((n : ℝ)+1)+x
  let b : ℝ := 2*(((n+1 : ℕ) : ℝ)+1)-x
  have hn := Nat.cast_nonneg (α := ℝ) n
  have ha : 2 ≤ a := by dsimp [a]; linarith [hx.1]
  have hab : a ≤ b := by dsimp [a,b]; push_cast; linarith [hx.2]
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hm : b⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hq hp).mpr hab
  have hhalf : a⁻¹ ≤ 1/2 := by rw [← one_div,div_le_div_iff₀ hp (by norm_num)]; linarith
  have hlo := inv_nonneg.mpr hq.le
  have hv := inner_lipschitz k hlo hm hhalf
  have hmono := (density_cone k).2 (show b⁻¹ ∈ Icc (0 : ℝ) 1 from ⟨hlo,by linarith⟩)
    (show a⁻¹ ∈ Icc (0 : ℝ) 1 from ⟨hlo.trans hm,by linarith⟩) hm
  have htop := density_unit k (x := b⁻¹) ⟨hlo,by linarith⟩
  have hs : (a⁻¹)^2 ≤ 1 := by nlinarith [pow_le_pow_left₀ (hlo.trans hm) hhalf 2]
  have hdiff : density k a⁻¹*(a⁻¹)^2 - density k b⁻¹*(b⁻¹)^2 ≤
      (3*(k : ℝ)+2)*(a⁻¹-b⁻¹) := by
    nlinarith only [hv,mul_nonneg (sub_nonneg.mpr hmono) (sub_nonneg.mpr hs),
      mul_nonneg (sub_nonneg.mpr htop) (sub_nonneg.mpr (pow_le_pow_left₀ hlo hm 2)),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ 2-(a⁻¹+b⁻¹) by linarith)]
  have hab' : b-a = 2*(1-x) := by dsimp [b,a]; push_cast; ring
  have he : a⁻¹-b⁻¹ = (b-a)*(a⁻¹*b⁻¹) := by field_simp
  have hsmall : a⁻¹*b⁻¹ ≤ majorant n := by
    have hu : ((n : ℝ)+1) ≤ a := by dsimp [a]; linarith [hx.1]
    have H : a⁻¹ ≤ ((n : ℝ)+1)⁻¹ := (inv_le_inv₀ hp (by positivity)).mpr hu
    unfold majorant
    rw [pow_two]
    exact mul_le_mul H (hm.trans H) hlo (by positivity)
  apply hdiff.trans
  rw [he,hab',← mul_assoc]
  exact mul_le_mul_of_nonneg_left hsmall (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2)))

theorem width (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    errorTerm k x ≤ constant*((k : ℝ)+1)*(1-x) := by
  obtain ⟨ha,hb⟩ := sums (density_cone k) hx
  have hs := (summable_nat_add_iff 1).mpr ha
  have ht := (hb.sub hs).tsum_le_tsum (fun n => shift_bound k n hx)
    (summable_majorant.mul_left ((3*(k : ℝ)+2)*(2*(1-x))))
  have main : errorTerm k x = ∑' n, (right (density k) n x-left (density k) (n+1) x) := by
    unfold errorTerm
    rw [density,full,ha.tsum_sub hb,hb.tsum_sub hs]
    linarith only [ha.tsum_eq_zero_add]
  rw [main]
  apply ht.trans
  rw [tsum_mul_left]
  have hM : 0 ≤ ∑' n : ℕ, majorant n := tsum_nonneg fun n => sq_nonneg _
  have h₁ := mul_nonneg hM (sub_nonneg.mpr hx.2)
  have h₂ := mul_nonneg (show 0 ≤ (k : ℝ)+1 by positivity) (sub_nonneg.mpr hx.2)
  unfold constant
  nlinarith only [h₁,h₂]

#print axioms width

end Arxiv.«2501.03234».ThetaPrefixEndpointDefect
