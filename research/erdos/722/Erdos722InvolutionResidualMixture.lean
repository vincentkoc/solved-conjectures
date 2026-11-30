import Erdos722MixedPoissonRecurrence

/-! Add the two orbit-specific size-bias recurrences before comparing the law
of their sum with a single Poisson law. -/
namespace Erdos722.PrescribedInvolution
open Finset PoissonOverlap
noncomputable section
variable {Ω : Type*} [Fintype Ω]

theorem mixed_residual_bound (W Z : Ω → ℕ) (μ ν e f : ℝ) (S : Finset ℕ)
    (first : ∑ j∈S,|weightedHit W (fun w => W w+Z w) (j+1)-μ*histogram (fun w => W w+Z w) j|≤e)
    (second : ∑ j∈S,|weightedHit Z (fun w => W w+Z w) (j+1)-ν*histogram (fun w => W w+Z w) j|≤f) :
    ∑ j∈S,|((j:ℝ)+1)*histogram (fun w => W w+Z w) (j+1)-(μ+ν)*histogram (fun w => W w+Z w) j|≤e+f := by
  let N := fun w => W w+Z w
  let A := fun j => weightedHit W N (j+1)-μ*histogram N j
  let B := fun j => weightedHit Z N (j+1)-ν*histogram N j
  calc
    _ ≤ ∑ j∈S,(|A j|+|B j|) := by
      apply sum_le_sum
      intro j _
      rw [←weighted_hit_sum W Z j,add_mul,add_sub_add_comm]
      exact abs_add_le _ _
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add first second

#print axioms mixed_residual_bound
end
end Erdos722.PrescribedInvolution
