import Green47BinaryAnticodeLength

/-! Splitting a weight budget at its highest binary digit adds exactly the
length of the corresponding simplex block. -/

namespace Green47BinaryBudgetDecomposition

open Green47BinaryAnticodeLength

theorem recurrence (w : ℕ) : capacity w=w+capacity (w/2) := by
  rcases Nat.eq_zero_or_pos w with rfl|hw
  · simp
  · exact capacity_step hw

theorem highest_bit (j r : ℕ) (hr : r < 2^j) :
    capacity (2^j+r)=(2*2^j-1)+capacity r := by
  induction j generalizing r with
  | zero =>
    have eq : r=0 := by simpa using hr
    rw [eq]; norm_num [recurrence 1,capacity_zero]
  | succ j ih =>
    have hm : 0 < 2^j := by positivity
    rw [pow_succ] at hr ⊢
    have small : r/2 < 2^j := by omega
    rw [recurrence (2^j*2+r),show (2^j*2+r)/2=2^j+r/2 by omega,ih _ small]
    have rem := recurrence r
    omega

end Green47BinaryBudgetDecomposition

#print axioms Green47BinaryBudgetDecomposition.recurrence
#print axioms Green47BinaryBudgetDecomposition.highest_bit
