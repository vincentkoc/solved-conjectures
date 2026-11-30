import Green39TerminalArithmeticWindow

/-! # Exact terminal values across gaps in the admissible integer costs -/

open Real Finset Green39PeriodicCoverSizes Green39TerminalStationaryMinimum Green39TerminalArithmeticWindow
open scoped Classical Pointwise

namespace Green39ExactPeriodicCost

theorem first_divisor {N k L d : ℕ} (dn : d ∣ N) (np : 0 < N) (large : k ≤ d)
    (first : ∀ h : ℕ,h ∣ N → k ≤ h → d ≤ h) (pos : 0 < L) (room : L ≤ d) : ceiling N k L=d := by
  have inside := Nat.le_of_dvd np dn
  have high := minimal room (show eligible N k d from ⟨inside,d,dn,large,dvd_refl _⟩)
  obtain ⟨low,_,h,hn,kh,hq⟩ := spec (large.trans inside) (room.trans inside)
  exact le_antisymm high ((first h hn kh).trans (Nat.le_of_dvd (pos.trans_le low) hq))

theorem exact_of_gap {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {k : ℕ} {ε : ℝ} (ok : bracket ε k A)
    (gap : ceiling (Fintype.card G) k ⌈(1-ε)*k*log k⌉₊=ceiling (Fintype.card G) k ⌈(1+ε)*k*log k⌉₊) :
    terminal k A=ceiling (Fintype.card G) k ⌈(1+ε)*k*log k⌉₊ := by
  obtain ⟨lo,hi⟩ := ok
  rw [gap] at lo
  exact le_antisymm hi lo

#print axioms first_divisor
#print axioms exact_of_gap

end Green39ExactPeriodicCost
