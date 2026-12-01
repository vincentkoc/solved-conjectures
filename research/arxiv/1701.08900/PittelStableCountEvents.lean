import PittelOriginalRectangularMoments

/-! All finite event probabilities and their two-firm specialization in the original uniform law. -/

set_option pp.fullNames true
open Finset MeasureTheory StableMarriage.Unbalanced
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

theorem event_integral (n m : ℕ) (E : Set ℕ) :
    (uniformProfile n m).toMeasure.real {p : Profile n m | numStableMatchings p ∈ E} =
      ∫ p, (if numStableMatchings p ∈ E then (1:ℝ) else 0) ∂(uniformProfile n m).toMeasure := by
  let s := {p : Profile n m | numStableMatchings p ∈ E}
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [← integral_indicator_one hs]
  congr 1

theorem two_probability {m : ℕ} (hm : 2 ≤ m) :
    (uniformProfile 2 m).toMeasure.real {p : Profile 2 m | numStableMatchings p=2} =
      1/(4*(m:ℝ)*(m-1)) := by
  have h := event_integral 2 m {2}
  have H := original_two hm (fun k => if k ∈ ({2}:Set ℕ) then (1:ℝ) else 0)
  norm_num only [Set.mem_singleton_iff,show (1:ℕ)≠2 by decide,if_false,if_true,
    sub_zero,zero_add] at h H
  refine h.trans ?_
  convert! H using 2

#print axioms Arxiv.«1701.08900».RankPatterns.event_integral
#print axioms Arxiv.«1701.08900».RankPatterns.two_probability

end Arxiv.«1701.08900».RankPatterns
