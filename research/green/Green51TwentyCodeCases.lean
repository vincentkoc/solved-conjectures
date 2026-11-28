import Green51TwentyRelationLists

/-! # The nine avoiding cases among the twenty-one even code presentations -/

open Finset Green51TenDimensions Green51SystematicChecks
namespace Green51TwentyCodeModels

def surviving : Finset (Fin 21) := {6,7,8,9,10,11,12,14,19}

private def obstructed (k : Fin 21) : Prop :=
  ∃ j : Fin 128, bitCount (row k j) 20 = 16 ∧
    16 ≤ (univ.filter (fun i : Fin 128 => row k i &&& row k j = row k i)).card

private instance (k : Fin 21) : Decidable (obstructed k) := by unfold obstructed; infer_instance

private theorem cases_test (k : Fin 21) : ¬obstructed k ↔ k ∈ surviving := by
  fin_cases k <;> decide +kernel

theorem avoids (k : Fin 21) : (¬∃ p,FlatAt (labelSet k) p) ↔ k ∈ surviving :=
  (not_congr (affine_iff k)).trans (cases_test k)

theorem surviving_card : surviving.card = 9 := by decide

end Green51TwentyCodeModels
#print axioms Green51TwentyCodeModels.avoids
#print axioms Green51TwentyCodeModels.surviving_card
