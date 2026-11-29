import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Counting common neighbours in a finite bipartite relation -/
namespace Erdos478.MixedTransitions
open Finset
noncomputable section
variable {X Y : Type*}

/-- Swapping the order of counting gives the exact common-neighbour second moment. -/
theorem response_square (A : Finset X) (B : Finset Y) (R : X → Y → Prop)
    [∀ x y,Decidable (R x y)] :
    ∑ x ∈ A, (B.filter (R x)).card^2 =
      ∑ b ∈ B, ∑ c ∈ B, (A.filter fun x => R x b ∧ R x c).card := by
  let both (x : X) (b c : Y) := if R x b ∧ R x c then 1 else 0
  have row (x : X) : (B.filter (R x)).card^2=∑ b ∈ B,∑ c ∈ B,both x b c := by
    rw [card_filter,pow_two,sum_mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    by_cases h : R x b <;> by_cases h' : R x c <;> simp [both,h,h']
  calc _ = ∑ x ∈ A,∑ b ∈ B,∑ c ∈ B,both x b c := sum_congr rfl fun x _ => row x
       _ = ∑ b ∈ B,∑ x ∈ A,∑ c ∈ B,both x b c := sum_comm
       _ = ∑ b ∈ B,∑ c ∈ B,∑ x ∈ A,both x b c := sum_congr rfl fun _ _ => sum_comm
       _ = _ := by simp only [card_filter,both]

#print axioms response_square
end
end Erdos478.MixedTransitions
