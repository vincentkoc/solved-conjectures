import ThetaPrefixShrinkingIntervals

/-! Endpoint concentration for the exact error on a finite antidiagonal. -/
noncomputable section
open Set Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaPrefixAntidiagonal
open ThetaPrefixInterlacing ThetaPrefixNeutralBranch ThetaPrefixShrinkingIntervals

def scaled (k s : ℕ) : ℝ := ((k : ℝ)+(s : ℝ)+2)*tailIntegral s (errorTerm k)

lemma nonneg (k s : ℕ) : 0 ≤ scaled k s := mul_nonneg (by positivity) (error_mass s k).1

lemma bound (k s : ℕ) :
    scaled k s ≤ ((k : ℝ)+(s : ℝ)+2) / (((s : ℝ)+1)*((k : ℝ)+2)^2) := by
  apply (mul_le_mul_of_nonneg_left (error_mass s k).2 (show 0 ≤ (k : ℝ)+(s : ℝ)+2 by positivity)).trans_eq
  simp [div_eq_mul_inv,mul_comm]

lemma left_bound (k s : ℕ) (h : k ≤ s) : scaled k s ≤ 2*majorant k := by
  apply (bound k s).trans
  unfold majorant
  have hr : (k : ℝ) ≤ s := by exact_mod_cast h
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hs := Nat.cast_nonneg (α := ℝ) s
  calc
    _ ≤ 2 / ((k : ℝ)+2)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith : (k : ℝ)+(s : ℝ)+2 ≤ 2*((s : ℝ)+1)) (by positivity) |>.trans_eq (by ring)
    _ ≤ _ := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        ((inv_le_inv₀ (by positivity) (by positivity)).mpr (by linarith)) 2) (by norm_num)

lemma right_bound (k s : ℕ) (h : s ≤ k) : scaled k s ≤ 2*majorant s := by
  apply (bound k s).trans
  unfold majorant
  have hr : (s : ℝ) ≤ k := by exact_mod_cast h
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hs := Nat.cast_nonneg (α := ℝ) s
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (2*((k : ℝ)+2))*((s : ℝ)+1)^2 := by gcongr; linarith
    _ ≤ _ := by
      have hu : (s : ℝ)+1 ≤ (k : ℝ)+2 := by linarith
      nlinarith [mul_nonneg (show 0 ≤ 2*((k : ℝ)+2)*((s : ℝ)+1) by positivity) (sub_nonneg.mpr hu)]

lemma along_right (k : ℕ) : Tendsto (scaled k) atTop (𝓝 0) := by
  have he := (boundary_limit k).const_mul ((k : ℝ)+2)
  rw [mul_zero] at he
  apply squeeze_zero (nonneg k) _ he
  intro s
  unfold scaled
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (error_mass s k).1
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) s), Nat.cast_nonneg (α := ℝ) s]

lemma along_left (s : ℕ) : Tendsto (fun k => scaled k s) atTop (𝓝 0) := by
  have he : Tendsto (fun k : ℕ => ((k : ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply squeeze_zero (fun k => nonneg k s) _ he
  intro k
  apply (bound k s).trans
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hs := Nat.cast_nonneg (α := ℝ) s
  rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have hm : (k : ℝ)+(s : ℝ)+2 ≤ ((s : ℝ)+1)*((k : ℝ)+2) := by
    nlinarith [mul_nonneg hk hs]
  calc
    _ ≤ (((s : ℝ)+1)*((k : ℝ)+2))*((k : ℝ)+1) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ ((s : ℝ)+1)*((k : ℝ)+2) by positivity) (show 0 ≤ (1:ℝ) by norm_num)]

private def low (n k : ℕ) : ℝ := if k ≤ n ∧ k ≤ n-k then scaled k (n-k) else 0
private def high (n k : ℕ) : ℝ := if k < n-k then scaled (n-k) k else 0

private theorem reconstruct (n : ℕ) :
    (∑ k ∈ range (n+1), scaled k (n-k)) = (∑' k, low n k) + ∑' k, high n k := by
  rw [tsum_eq_sum (s := range (n+1)) (f := low n) (fun k hk => by
    rw [Finset.mem_range] at hk; simp [low,show ¬k ≤ n by omega])]
  rw [tsum_eq_sum (s := range (n+1)) (f := high n) (fun k hk => by
    rw [Finset.mem_range] at hk; simp [high,show ¬k < n-k by omega])]
  rw [← sum_range_reflect (high n), ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using hk
  have hn : n-(n-k) = k := by omega
  by_cases h : k ≤ n-k
  · simp [low,high,hk',h,hn,show ¬n-k < k by omega]
  · simp [low,high,h,hn,show n-k < k by omega]

theorem negligible :
    Tendsto (fun n => ∑ k ∈ range (n+1), scaled k (n-k)) atTop (𝓝 0) := by
  have hbound := summable_majorant.mul_left (2 : ℝ)
  have hlow : Tendsto (fun n => ∑' k, low n k) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := low) (g := fun _ => (0 : ℝ)) hbound
    simp only [tsum_zero] at h
    apply h
    · intro k
      apply ((along_right k).comp (tendsto_sub_atTop_nat k)).congr'
      filter_upwards [eventually_ge_atTop (2*k)] with n hn
      simp [low,show k ≤ n by omega,show k ≤ n-k by omega]
    · filter_upwards with n k
      unfold low
      split_ifs with hk
      · simpa [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _)] using left_bound k (n-k) hk.2
      · simp only [norm_zero,majorant]
        positivity
  have hhigh : Tendsto (fun n => ∑' k, high n k) atTop (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := high) (g := fun _ => (0 : ℝ)) hbound
    simp only [tsum_zero] at h
    apply h
    · intro k
      apply ((along_left k).comp (tendsto_sub_atTop_nat k)).congr'
      filter_upwards [eventually_ge_atTop (2*k+1)] with n hn
      simp [high,show k < n-k by omega]
    · filter_upwards with n k
      unfold high
      split_ifs with hk
      · simpa [Real.norm_eq_abs,abs_of_nonneg (nonneg _ _)] using right_bound (n-k) k hk.le
      · simp only [norm_zero,majorant]
        positivity
  simpa only [reconstruct,add_zero] using hlow.add hhigh

#print axioms negligible

end Arxiv.«2501.03234».ThetaPrefixAntidiagonal
