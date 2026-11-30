import FormalConjectures.Wikipedia.RowlandSequence

/-! The coordinate at physical index `i + 1` is the excess of Rowland's sequence
above `i + 2`. Each jump divides its starting coordinate. -/

namespace RowlandSequence.IncrementWindows

def coord : ℕ → ℕ
  | 0 => 5
  | i + 1 => coord i + (i + 2).gcd (coord i) - 1

theorem realises (i : ℕ) : rowlandSeq (i + 1) = coord i + i + 2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have hg : 0 < (i + 2).gcd (coord i) := Nat.gcd_pos_of_pos_left _ (by omega)
    change rowlandSeq (i + 1) + (i + 2).gcd (rowlandSeq (i + 1)) = _
    rw [ih, show coord i + i + 2 = coord i + (i + 2) by omega, Nat.gcd_add_self_right]
    simp only [coord]
    omega

theorem increment (i : ℕ) : rowlandDiff (i + 2) = (i + 2).gcd (coord i) := by
  change rowlandSeq (i + 1) + (i + 2).gcd (rowlandSeq (i + 1)) - rowlandSeq (i + 1) = _
  rw [Nat.add_sub_cancel_left, realises, show coord i + i + 2 = coord i + (i + 2) by omega,
    Nat.gcd_add_self_right]

theorem lower (i : ℕ) : i + 2 ≤ coord i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h := Nat.gcd_pos_of_pos_left (coord i) (show 0 < i + 2 by omega)
    change _ ≤ coord i + (i + 2).gcd (coord i) - 1
    by_cases e : coord i = i + 2
    · rw [e, Nat.gcd_self]; omega
    · omega

theorem upper (i : ℕ) : coord (i + 2) ≤ 2 * (i + 2) + 1 := by
  induction i with
  | zero => decide
  | succ i ih =>
    let t := i + 2
    change coord t ≤ 2*t+1 at ih
    let g := (t+2).gcd (coord t)
    have hd : g ∣ 2*(t+2) - coord t := Nat.dvd_sub
      (dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2) (Nat.gcd_dvd_right _ _)
    have hg := Nat.le_of_dvd (show 0 < 2*(t+2) - coord t by omega) hd
    change coord t + g - 1 ≤ 2 * (t+1) + 1
    omega

#print axioms RowlandSequence.IncrementWindows.realises
#print axioms RowlandSequence.IncrementWindows.increment
#print axioms RowlandSequence.IncrementWindows.lower
#print axioms RowlandSequence.IncrementWindows.upper

end RowlandSequence.IncrementWindows
