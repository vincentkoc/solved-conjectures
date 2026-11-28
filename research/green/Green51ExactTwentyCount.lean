import Green51StabilizerModel06
import Green51StabilizerModel07
import Green51StabilizerModel08
import Green51StabilizerModel09
import Green51StabilizerModel10
import Green51StabilizerModel11
import Green51StabilizerModel12
import Green51StabilizerModel14
import Green51StabilizerModel19
import Mathlib.Data.Fintype.Powerset

/-! # The exact labelled count of twenty-point extremizers in dimension twelve -/

open Finset Green50Downsets Green51TwentyCodeModels Green51ModelStabilizers
namespace Green51TwentyLabelCount
local notation "V" => Cube 12

theorem orders_verified (k : Fin 21) (hk : k∈surviving) : symmetryCount k=orders k := by
  simp only [surviving,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact order6
  · exact order7
  · exact order8
  · exact order9
  · exact order10
  · exact order11
  · exact order12
  · exact order14
  · exact order19

theorem total : Nat.card {A : Finset V // Extremal A} =
    9955624331606084542826798844855403564498944000 := total_of_orders orders_verified

/-- The reciprocal probability for a uniformly chosen twenty-point set lies
strictly between these two consecutive integers. -/
theorem reciprocal_probability :
    69635115 * Nat.card {A : Finset V // Extremal A} < Nat.card {A : Finset V // A.card=20} ∧
    Nat.card {A : Finset V // A.card=20} < 69635116 * Nat.card {A : Finset V // Extremal A} := by
  rw [total,Nat.card_eq_fintype_card,Fintype.card_finset_len]
  have size : Fintype.card V=4096 := by simp [Cube]
  rw [size]
  decide +kernel

end Green51TwentyLabelCount
#print axioms Green51TwentyLabelCount.orders_verified
#print axioms Green51TwentyLabelCount.total
#print axioms Green51TwentyLabelCount.reciprocal_probability
