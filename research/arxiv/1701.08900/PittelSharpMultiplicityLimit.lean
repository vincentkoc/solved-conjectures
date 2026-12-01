import PittelMultiplicityCoefficient
import PittelStableCountEvents

/-! The original uniform market has a sharp inverse-square multiplicity probability. -/

set_option pp.fullNames true
open Filter MeasureTheory StableMarriage.Unbalanced
open scoped Topology

namespace Arxiv.«1701.08900».RankPatterns

theorem original_multiple_limit {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun m : ℕ => (m:ℝ)^2*(uniformProfile n m).toMeasure.real
      {p : Profile n m | 1<numStableMatchings p}) atTop (𝓝 ((n.choose 2:ℝ)/4)) := by
  have h := second_order hn multipleTest
  have h₁ : multipleTest 1=0 := by simp [multipleTest]
  simp only [h₁,sub_zero,multiplicity_coefficient hn] at h
  have hk : (((n^2-2).factorial:ℕ):ℝ)≠0 := by positivity
  have he : (n.choose 2:ℝ)*(n^2-2).factorial/4/(n^2-2).factorial = (n.choose 2:ℝ)/4 := by field_simp
  rw [he] at h
  apply h.congr
  intro m
  congr 1
  refine Eq.trans ?_ (event_integral n m {s | 1 < s}).symm
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : 1 < numStableMatchings p <;> simp [multipleTest,hp]

#print axioms Arxiv.«1701.08900».RankPatterns.original_multiple_limit

end Arxiv.«1701.08900».RankPatterns
