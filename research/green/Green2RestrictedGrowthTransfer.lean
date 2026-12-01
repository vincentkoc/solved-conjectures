import Green2ShiftBoundaryBound

/-! The logarithmic growth asked for in Green 2 on sets with small translation boundary. -/

namespace Green2RestrictedGrowthTransfer

open Filter Green2ShiftBoundaryBound

theorem boundary_le_card (A : Finset ℤ) (t : ℤ) : boundary A t ≤ A.card :=
  (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_image_le

private theorem log_factor {k n : ℕ} (hk : k ≤ n) (hn : 1 ≤ Real.log n) :
    2*((Nat.log 2 k : ℝ) + 2) ≤ 8 * Real.log n := by
  have h1 : (Nat.log 2 k : ℝ) ≤ (Nat.log 2 n : ℝ) := by
    exact_mod_cast Nat.log_mono_right hk
  have h2 := Real.natLog_le_logb n 2
  rw [Real.logb] at h2
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hhalf : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h3 := (le_div_iff₀ hpos).mp h2
  have h4 := mul_le_mul_of_nonneg_left hhalf (show (0:ℝ) ≤ (Nat.log 2 n : ℝ) by positivity)
  linarith

private theorem force {n m k d : ℕ} {F H : ℝ} (hF : 0 ≤ F) (hn : 1 ≤ Real.log n)
    (cap : (n : ℝ) ≤ F * (4*(m:ℝ)+1) * k) (hFH : F ≤ H)
    (allow : H * (5 * Real.log n ^ d) * k ≤ n) :
    Real.log n ^ d ≤ m := by
  by_contra! small
  have hn0 : 0 < n := by by_contra! hz; norm_num [Nat.eq_zero_of_le_zero hz] at hn
  have hp : 1 ≤ Real.log n ^ d := one_le_pow₀ hn
  have hk : 0 < (k:ℝ) := by
    by_contra! hz
    have he : (k:ℝ) = 0 := le_antisymm hz (by positivity)
    rw [he, mul_zero] at cap
    exact (not_le_of_gt (by exact_mod_cast hn0 : (0:ℝ) < n)) cap
  have hfp : 0 < F := by
    by_contra! hf
    rw [le_antisymm hf hF, zero_mul, zero_mul] at cap
    exact (not_le_of_gt (by exact_mod_cast hn0 : (0:ℝ) < n)) cap
  have hs : 4*(m:ℝ)+1 < 5*Real.log n ^ d := by linarith
  have hlt := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hs hfp) hk
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hFH (show 0 ≤ 5 * Real.log n ^ d by linarith)) hk.le
  linarith

theorem arbitrary_step (A : Finset ℤ) (t : ℤ) (ht : t ≠ 0) (d : ℕ)
    (hn : 1 ≤ Real.log A.card)
    (allow : 40 * Real.log A.card ^ (d+1) * boundary A t ≤ A.card) :
    Real.log A.card ^ d ≤ Green2.maxRestrictedSumAvoidingSubsetSize A := by
  let k := boundary A t
  apply force (F := 2*((Nat.log 2 k : ℝ)+2)) (H := 8*Real.log A.card)
      (k := k) (by positivity) hn
  · have h := all_shifts A t ht
    exact_mod_cast (show A.card ≤ 2*(Nat.log 2 k+2)*(4*Green2.maxRestrictedSumAvoidingSubsetSize A+1)*k by
      simpa [k, Nat.mul_assoc] using h)
  · exact log_factor (boundary_le_card A t) hn
  · convert allow using 1
    dsimp [k]
    ring

theorem odd_step (A : Finset ℤ) (t : ℤ) (ht : Odd t.natAbs) (d : ℕ)
    (hn : 1 ≤ Real.log A.card)
    (allow : 5 * Real.log A.card ^ d * boundary A t ≤ A.card) :
    Real.log A.card ^ d ≤ Green2.maxRestrictedSumAvoidingSubsetSize A := by
  apply force (F := 1) (H := 1) (k := boundary A t) zero_le_one hn
  · simpa only [one_mul] using
      (show (A.card:ℝ) ≤ (4*(Green2.maxRestrictedSumAvoidingSubsetSize A:ℝ)+1)*(boundary A t:ℝ)
        by exact_mod_cast odd_shifts A t ht)
  · rfl
  · simpa using allow

theorem canonical :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℤ, A.card = n →
      (∃ t : ℤ, (t ≠ 0 ∧ 40 * Real.log n ^ 101 * boundary A t ≤ n) ∨
        (Odd t.natAbs ∧ 5 * Real.log n ^ 100 * boundary A t ≤ n)) →
      (Green2.maxRestrictedSumAvoidingSubsetSize A : ℝ) ≥ Real.log n ^ 100 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn
  rintro A rfl ⟨t, ⟨ht,ha⟩ | ⟨ht,ha⟩⟩
  · exact arbitrary_step A t ht 100 hn ha
  · exact odd_step A t ht 100 hn ha

end Green2RestrictedGrowthTransfer
