import Erdos722OddMatchingDimension

/-! After one translated block pair has been exposed, every second pair touching
its points saves a power of the group order in the range `r < k ≤ 2*r`. -/

namespace Erdos722.DenseRegularCollisions
open OddRegularPoisson

/-- At untouched points the exponent agrees with the unconditioned mean. -/
theorem untouched_dimension {r k : ℕ} (dense : k ≤ 2*r) :
    matchingDimension k 0 0 + r + r = 2*k + (2*r+1-k) := by
  simp only [matchingDimension, Nat.zero_add, Nat.zero_le, if_true, Nat.sub_zero, max_self]
  omega

/-- Any contact saves a power, even when both new blocks are fully exposed. -/
theorem contact_dimension {r k a b : ℕ} (rank : 0 < r) (dense : k ≤ 2*r)
    (ha : a ≤ k) (hb : b ≤ k) (contact : 0 < a+b) :
    matchingDimension k a b + (r-a) + (r-b) ≤ (2*k-a-b) + (2*r-k) := by
  unfold matchingDimension
  split <;> omega

#print axioms untouched_dimension
#print axioms contact_dimension
end Erdos722.DenseRegularCollisions
