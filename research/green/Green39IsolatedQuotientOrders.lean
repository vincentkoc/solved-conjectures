import Green39QuotientCoverTransport
import Green39CyclicCoverFibres

/-! # Reading the terminal cover from a cyclic quotient below the next eligible subgroup order -/

open Finset Green39ListExpansionMinimum Green39TerminalStationaryMinimum Green39TerminalQuotientCost
open Green39QuotientCoverTransport Green39CyclicCoverFibres
open scoped Classical Pointwise

namespace Green39IsolatedQuotientOrders

def isolated (N k d R : ℕ) : Prop := ∀ h : ℕ,h ∣ N → k ≤ h → h ≤ R*d → h=d

variable {q d : ℕ} [NeZero q] [NeZero (q*d)]

theorem below_gap {A : Finset (ZMod (q*d))} (ne : A.Nonempty) {k R : ℕ} (dp : 0 < d)
    (fits : k ≤ d) (gap : isolated (q*d) k d R) (low : terminal k A ≤ R*d) :
    terminal k A=d*minimum 0 0 (A.image (project (q:=q) (d:=d))) := by
  have sizeN : d ≤ q*d := by simpa using Nat.mul_le_mul_right d (NeZero.pos q)
  obtain ⟨H,large,exact_cost⟩ := attained ne (by simpa using fits.trans sizeN)
  have pos := positive _ (ne.image (QuotientAddGroup.mk' H))
  have small : Nat.card H ≤ quotientCost A H := by
    simpa [quotientCost] using Nat.mul_le_mul_left (Nat.card H) pos
  have div := H.card_addSubgroup_dvd_card
  have hd := gap (Nat.card H) (by simpa [Nat.card_eq_fintype_card] using div) large (small.trans (exact_cost ▸ low))
  rw [same_kernel dp H hd,quotient _ onto _ ne,kernel_size (NeZero.pos q)] at exact_cost
  exact exact_cost

theorem local_cost {A : Finset (ZMod (q*d))} (ne : A.Nonempty) {k R : ℕ}
    (dp : 0 < d) (fits : k ≤ d) (gap : isolated (q*d) k d R) :
    terminal k A ≤ R*d ↔ minimum 0 0 (A.image (project (q:=q) (d:=d))) ≤ R := by
  let f := project (q:=q) (d:=d)
  have sz : Nat.card f.ker=d := kernel_size (d:=d) (NeZero.pos q)
  have projected := quotient f onto A ne
  have price : quotientCost A f.ker=d*minimum 0 0 (A.image f) := by simpa only [sz] using projected
  constructor
  · intro low
    have actual := below_gap ne dp fits gap low
    rw [actual,Nat.mul_comm R d] at low
    exact Nat.le_of_mul_le_mul_left low dp
  · intro cap
    calc
      terminal k A ≤ quotientCost A f.ker := upper ne f.ker (fits.trans_eq sz.symm)
      _ = d*minimum 0 0 (A.image f) := price
      _ ≤ R*d := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left d cap

#print axioms local_cost
#print axioms below_gap

end Green39IsolatedQuotientOrders
