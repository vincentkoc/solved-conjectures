import TelgarskyFiniteFailure
import TelgarskyWallisComparison

/-! A necessary cube-root window for central Slud bounds on even sample sizes. -/

open NNReal ProbabilityTheory Filter Topology

namespace Arxiv.«0911.2077».UpperHalf

private theorem gap_pos_iff (k : ℕ) (p : unitInterval) :
    0 < tailGap k p ↔
    (binomial (2 * k) p).real (Set.Icc k (2 * k)) < 1 - cdf (gaussianReal 0 1)
      ((1 / 2 - (p : ℝ)) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / Real.sqrt (p * (1 - (p : ℝ)))) := by
  rw [tailGap, prefix_eq_missing]
  have hs : (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) = Real.sqrt (2 * (k : ℝ)) := by simp
  rw [hs]
  unfold score
  constructor <;> intro h <;> linarith

/-- For every fixed `A > 1/4`, the uncorrected central Slud inequality fails uniformly at
all upper-half biases satisfying `k (p - 1/2)^3 ≥ A`, once the even sample size is large. -/
theorem cube_root_failure {A : ℝ} (hA : 1 / 4 < A) :
    ∀ᶠ k : ℕ in atTop, ∀ p : unitInterval, 1 / 2 < (p : ℝ) → (p : ℝ) < 1 →
      A ≤ (k : ℝ) * ((p : ℝ) - 1 / 2) ^ 3 →
      (binomial (2 * k) p).real (Set.Icc k (2 * k)) < 1 - cdf (gaussianReal 0 1)
        ((1 / 2 - (p : ℝ)) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / Real.sqrt (p * (1 - (p : ℝ)))) := by
  let ε := min (1 / 4 : ℝ) ((16 * A - 4) / 34)
  have he : 0 < ε := lt_min (by norm_num) (by linarith)
  have heu : ε ≤ 1 / 4 := min_le_left _ _
  have hec : ε ≤ (16 * A - 4) / 34 := min_le_right _ _
  let t : unitInterval := ⟨1 / 2 + ε, by constructor <;> linarith⟩
  filter_upwards [eventually_slud_failure he] with k hfar p hp hp' hsize
  by_cases h : 1 / 2 + ε ≤ (p : ℝ)
  · exact hfar p h hp'
  · have ht := (gap_pos_iff k t).mpr (hfar t le_rfl (show 1 / 2 + ε < 1 by linarith))
    apply (gap_pos_iff k p).mp
    exact ht.trans_le (gap_antitone k hp (le_of_not_ge h) (show 1 / 2 + ε ≤ 3 / 4 by linarith)
      hsize (by change 4 + 17 * (1 / 2 + ε - 1 / 2) < 16 * A; linarith))

/-- The pinned declaration includes its central-atom correction and quantifies over lower-half
biases. This equality compares its type without invoking the assertion. -/
theorem source_statement :
    (type_of% Arxiv.«0911.2077».arxiv.id0911_2077.conjecture6_3) =
      (∀ (p : ℝ) (hp : p ∈ Set.Ioo 0 (1 / 2 : ℝ)) (k : ℕ), 0 < k →
        ∀ σ : ℝ, σ = Real.sqrt (p * (1 - p)) →
          1 - cdf (gaussianReal 0 1) ((1 / 2 - p) * (NNReal.sqrt (2 * k : ℝ≥0) : ℝ) / σ) +
            1 / 2 * ((2 * k).choose k : ℝ) * σ ^ (2 * k) ≤
            (binomial (2 * k) ⟨p, hp.1.le, hp.2.le.trans (by norm_num)⟩).real
              (Set.Icc k (2 * k))) := rfl

#print axioms Arxiv.«0911.2077».UpperHalf.source_statement

#print axioms Arxiv.«0911.2077».UpperHalf.cube_root_failure

end Arxiv.«0911.2077».UpperHalf
