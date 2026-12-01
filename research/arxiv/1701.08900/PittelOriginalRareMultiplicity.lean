import PittelStableCountRemainder

/-! Sharp probability estimates for the original rectangular uniform preference model. -/

set_option pp.fullNames true
open Filter MeasureTheory StableMarriage.Unbalanced Asymptotics
open scoped Topology Classical

namespace Arxiv.«1701.08900».RankPatterns

theorem original_event_remainder {n : ℕ} (hn : 2 ≤ n) (E : Set ℕ) :
    (fun m : ℕ => (uniformProfile n m).toMeasure.real {p : Profile n m | numStableMatchings p ∈ E}-
      (if 1∈E then 1 else 0)-
      ((n.choose 2:ℝ)/4*((if 2∈E then 1 else 0)-(if 1∈E then 1 else 0)))/(m:ℝ)^2)
      =O[atTop] (fun m : ℕ => 1/(m:ℝ)^3) := by
  simp_rw [event_integral n _ E]
  exact original_remainder hn (fun s => if s∈E then 1 else 0)

theorem original_multiple_error {n : ℕ} (hn : 2 ≤ n) :
    (fun m : ℕ => (uniformProfile n m).toMeasure.real {p : Profile n m | 1<numStableMatchings p}-
      ((n.choose 2:ℝ)/4)/(m:ℝ)^2) =O[atTop] (fun m : ℕ => 1/(m:ℝ)^3) := by
  have H := original_event_remainder hn {s | 1<s}
  norm_num only [Set.mem_ofPred_eq,lt_irrefl,if_false,show 1<2 by decide,if_true,sub_zero,mul_one] at H
  exact H

theorem original_three_bound {n : ℕ} (hn : 2 ≤ n) :
    (fun m : ℕ => (uniformProfile n m).toMeasure.real {p : Profile n m | 3 ≤ numStableMatchings p})
      =O[atTop] (fun m : ℕ => 1/(m:ℝ)^3) := by
  have H := original_event_remainder hn {s | 3 ≤ s}
  norm_num only [Set.mem_ofPred_eq,show ¬3≤1 by decide,show ¬3≤2 by decide,if_false,sub_zero,mul_zero,zero_div] at H
  exact H

#print axioms Arxiv.«1701.08900».RankPatterns.original_multiple_error
#print axioms Arxiv.«1701.08900».RankPatterns.original_three_bound

end Arxiv.«1701.08900».RankPatterns
