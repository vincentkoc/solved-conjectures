import Green51DiscreteRankCorrelations

/-! # the closed dyadic scale and its finite rank approximations -/

open scoped Pointwise

open Filter Set
open scoped Topology

namespace Green51TripleCubicSpectra

noncomputable def weight (a : ℕ) : ℝ := 1/(2:ℝ)^a
def Weights : Set ℝ := insert 0 (Set.range weight)

theorem decay : Tendsto weight atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0)
  simpa only [one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ (2:ℝ)⁻¹) (by norm_num : (2:ℝ)⁻¹<1))

theorem monotone_iff {a b : ℕ} : weight a ≤ weight b ↔ b ≤ a := by
  unfold weight
  rw [one_div_le_one_div (by positivity) (by positivity)]
  exact (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).le_iff_le

theorem closed_weights : IsClosed Weights := decay.isCompact_insert_range.isClosed

theorem bounds {x : ℝ} (h : x∈Weights) : 0 ≤ x ∧ x ≤ 1 := by
  rcases h with h|⟨j,rfl⟩
  · rw [h]; norm_num
  · exact ⟨by unfold weight; positivity,by simpa [weight] using (monotone_iff.mpr (Nat.zero_le j))⟩

theorem truncation {x : ℝ} (h : x∈Weights) (n : ℕ) : ∃ a ≤ n,weight a=max x (weight n) := by
  rcases h with h|⟨j,rfl⟩
  · exact ⟨n,le_rfl,by rw [h,max_eq_right (by unfold weight; positivity)]⟩
  · by_cases hj : j ≤ n
    · exact ⟨j,hj,(max_eq_left (monotone_iff.mpr hj)).symm⟩
    · exact ⟨n,le_rfl,(max_eq_right (monotone_iff.mpr (by omega))).symm⟩

end Green51TripleCubicSpectra

#print axioms Green51TripleCubicSpectra.decay
#print axioms Green51TripleCubicSpectra.monotone_iff
#print axioms Green51TripleCubicSpectra.closed_weights
#print axioms Green51TripleCubicSpectra.bounds
#print axioms Green51TripleCubicSpectra.truncation
