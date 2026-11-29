import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Linarith

/-! Stability of the probability recurrence for the common-block count of a randomly relabelled design. -/
namespace Erdos722.PoissonOverlap
open Filter Topology Finset
noncomputable section

/-- An approximate recurrence with a zero initial error controls the whole summable error. -/
theorem recurrence_error {a e : ℕ → ℝ} {μ : ℝ} (small : μ < 1) (zero : a 0 = 0)
    (ha : Summable (fun j => |a j|)) (he : Summable e)
    (step : ∀ j, |a (j+1)| ≤ μ * |a j| + e j) :
    (∑' j, |a j|) ≤ (∑' j, e j) / (1-μ) := by
  have shift : (∑' j, |a (j+1)|) = ∑' j, |a j| := by
    simpa [zero] using ha.sum_add_tsum_nat_add 1
  have hs : Summable (fun j => |a (j+1)|) := (summable_nat_add_iff 1).2 ha
  have tot := hs.tsum_le_tsum step ((ha.mul_left μ).add he)
  rw [shift,(ha.mul_left μ).tsum_add he,tsum_mul_left] at tot
  apply (le_div_iff₀ (by linarith : 0 < 1-μ)).mpr
  linarith only [tot]

#print axioms recurrence_error
end
end Erdos722.PoissonOverlap
