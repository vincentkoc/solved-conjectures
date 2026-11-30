import Green39FastTerminalCover
import Green39TerminalSourceScope

/-! # Exact finite-order readout of every terminal atom below a budget -/

open Finset Green39FastTerminalCover Green39PreterminalGrowth Green39TerminalStationaryMinimum
open Green39ListExpansionMinimum Green39TerminalSourceScope Green39IndependentSliceProbability Green39SliceExtensions
open scoped Classical Pointwise

namespace Green39FiniteQuotientReadout

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem atom {A : Finset G} {k r b x : ℕ} (ne : A.Nonempty) (kp : 0 < k) (fit : k ≤ Fintype.card G)
    (room : b ≤ r*((k+1)/2)) (small : x ≤ b) : minimum k r A=x ↔ terminal k A=x := by
  have base : 0 < minimum k 0 A := by
    by_contra! zero
    obtain ⟨T,cap,full⟩ := (ordinary ne fit).mp zero
    have empty := card_eq_zero.mp (Nat.le_zero.mp cap)
    have hit : (0:G) ∈ A+T := full.symm ▸ mem_univ _
    simp [empty] at hit
  have bounds := estimate (r:=r) kp ne fit (half_admissible _ _)
  constructor
  · intro observed
    have price := bounds.1
    rw [observed] at price
    rcases min_le_iff.mp price with low|high
    · exact le_antisymm low (observed ▸ bounds.2)
    · omega
  · intro final
    have cost := half_rate (r:=r) kp ne fit (by omega)
    exact cost.trans final

theorem chance_eq {k r b x : ℕ} (kp : 0 < k) (fit : k ≤ Fintype.card G)
    (room : b ≤ r*((k+1)/2)) (small : x ≤ b) :
    chance (fun A : Finset G => minimum k r A=x) k=chance (fun A : Finset G => terminal k A=x) k := by
  have eq : good (fun A : Finset G => minimum k r A=x) k=good (fun A : Finset G => terminal k A=x) k := by
    ext A
    simp only [mem_good]
    exact and_congr_right fun sz => atom (card_pos.mp (sz ▸ kp)) kp fit room small
  unfold chance
  rw [eq]

theorem four_blocks {k d : ℕ} (kp : 0 < k) :
    2*d ≤ (4*(d ⌈/⌉ k))*((k+1)/2) := by
  have rounds : d ≤ k*(d ⌈/⌉ k) := (ceilDiv_le_iff_le_mul kp).mp le_rfl
  have half : k ≤ 2*((k+1)/2) := by omega
  have prod := Nat.mul_le_mul_left (d ⌈/⌉ k) half
  nlinarith only [rounds,prod]

#print axioms atom
#print axioms chance_eq
#print axioms four_blocks

end Green39FiniteQuotientReadout
