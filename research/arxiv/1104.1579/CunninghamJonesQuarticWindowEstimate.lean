import CunninghamJonesQuarticBankSeparation
import CunninghamJonesQuarticBankHeights

/-! An explicit square gap applies to every nonempty selection from the quartic window. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset JonesEffectiveSquareGaps
noncomputable section

theorem bank_value_nonsquare {H u : ℕ} {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k≤H) (large : 1024*(H+1)^2≤2*u+1) :
    ¬IsSquare ((bank ℤ H S).eval (argument H u : ℤ)) := by
  have e : 2*(3*S.card)=6*S.card := by omega
  have bound := argument_above ne inside large
  apply bounded_square_values _ (m:=3*S.card) (B:=budget H S) (by have := card_pos.mpr ne;omega)
    bound.1 (by rw [e];exact (bank_shape ℤ H S).2) (bank_shape ℤ H S).1
  · rw [e];exact bank_four H S
  · rw [e];exact fun _ => deficit_bound H S
  · exact bank_nonsquare H ne inside
  · exact bound.2

#print axioms bank_value_nonsquare
end
end CunninghamChain.JonesQuarticBanks
