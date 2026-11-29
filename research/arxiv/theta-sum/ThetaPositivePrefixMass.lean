import ThetaSharpPrefixMass

/-! Positive real transfer mass at every depth and a uniform harmonic lower bound. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaPositivePrefixMass
open ThetaPrefixInterlacing ThetaPrefixNeutralBranch ThetaPrefixShrinkingIntervals ThetaSharpPrefixMass

theorem positive_density (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < density n x := by
  induction n generalizing x with
  | zero => exact zero_lt_one
  | succ n ih =>
    let a := (2-x)⁻¹
    let b := (2+x)⁻¹
    have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr (by linarith [hx.2]),
      (inv_lt_one₀ (by linarith [hx.2])).mpr (by linarith [hx.2])⟩
    have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨inv_pos.mpr (by linarith [hx.1]),
      (inv_lt_one₀ (by linarith [hx.1])).mpr (by linarith [hx.1])⟩
    have hba : b < a := (inv_lt_inv₀ (by linarith [hx.1]) (by linarith [hx.2])).mpr (by linarith [hx.1])
    have hd := (density_cone n).2 (Ioo_subset_Icc_self hb) (Ioo_subset_Icc_self ha) hba.le
    have hfirst : right (density n) 0 x < left (density n) 0 x := by
      simp only [left,right,weight,Nat.cast_zero,zero_add,mul_one]
      exact (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hba hb.1.le (by decide : 2 ≠ 0)) (ih hb)).trans_le
        (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
    have hu : x ∈ ThetaPrefixInterlacing.unitInterval := Ioo_subset_Icc_self hx
    obtain ⟨hl,hr⟩ := sums (density_cone n) hu
    exact (sub_pos.mpr hfirst).trans_le ((hl.sub hr).le_tsum 0
      (fun i _ => sub_nonneg.mpr (between (density_cone n) i hu).2.2))

theorem positive_mass (n : ℕ) : 0 < mass n := by
  have hi := integrable (density_cont n) 0
  simp only [start,Nat.cast_zero,zero_add,inv_one,sub_self] at hi
  simpa only [mass,tailIntegral,start,Nat.cast_zero,zero_add,inv_one,sub_self] using
    intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun _ h => positive_density n h) zero_lt_one

theorem harmonic_lower : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ((n : ℝ)+1)*mass n := by
  let v (n : ℕ) := ((n : ℝ)+1)*mass n
  have hv (n : ℕ) : 0 < v n := mul_pos (by positivity) (positive_mass n)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (one_step.eventually (lt_mem_nhds (by norm_num : (1/2 : ℝ) < 1)))
  have small (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n < m, c ≤ v n := by
    induction m with
    | zero => exact ⟨1,zero_lt_one,by omega⟩
    | succ m ih =>
      obtain ⟨c,hc,h⟩ := ih
      refine ⟨min c (v m),lt_min hc (hv m),?_⟩
      intro n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hi|rfl
      · exact (min_le_left _ _).trans (h n hi)
      · exact min_le_right _ _
  obtain ⟨c,hc,h⟩ := small N
  refine ⟨min c (1/2),lt_min hc (by norm_num),?_⟩
  intro n
  by_cases hn : n < N
  · exact (min_le_left _ _).trans (h n hn)
  · exact (min_le_right _ _).trans (hN n (by omega)).le

#print axioms positive_mass
#print axioms harmonic_lower
end Arxiv.«2501.03234».ThetaPositivePrefixMass
