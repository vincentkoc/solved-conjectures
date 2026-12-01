import Erdos478FallingDiscriminantWitnesses
import Erdos478RootOrderingDiscriminants
import Erdos478IndependentGapActions

/-! All sign vectors occur for the fourteen gap polynomials in one splitting extension. -/

namespace Erdos478.DiscriminantCharacters
open Polynomial Finset Equiv FrobeniusCounts BinaryGap FirstCollision
open scoped Classical
noncomputable section

theorem length_conditions (i : Fin 14) :
    (lengthAt i).Prime ∧ 23 ≤ lengthAt i ∧ lengthAt i ≤ 79 := by
  revert i
  decide +kernel

variable (K : Type*) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]

theorem simultaneous_signs (split : ∀ i : Fin 14, ((rationalGap (lengthAt i)).map (algebraMap ℚ K)).Splits)
    (y : Fin 14 → ℤˣ) :
    ∃ g : Aut K, ∀ i, gapSign K (lengthAt i) g = y i := by
  classical
  let e (i : Fin 14) : Fin (lengthAt i) ≃ GapRoots K (lengthAt i) :=
    Fintype.equivOfCardEq ((Fintype.card_fin _).trans (gap_card K (length_conditions i).1 (split i)).symm)
  apply signs_surjective _ _ y
  intro S hS
  exact detects_square (fun i ↦ (gapDiscriminant (lengthAt i) : ℚ)) (fun i ↦ gapOrientation (e i))
    (fun i ↦ by simpa using orientation_square (length_conditions i).1.pos (e i) (split i))
    (fun i ↦ gapSign K (lengthAt i)) (fun g i ↦ orientation_action (e i) g) S
    (discriminants_independent hS)

#print axioms simultaneous_signs
end
end Erdos478.DiscriminantCharacters
