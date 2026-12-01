import Erdos478GapCharactersMod3
import Erdos478GapCharactersMod5
import Erdos478GapCharactersMod7
import Erdos478GapCharactersMod11
import Erdos478GapCharactersMod13
import Erdos478GapCharactersMod17
import Erdos478GapCharactersMod19
import Erdos478GapCharactersMod23
import Erdos478GapCharactersMod29
import Erdos478GapCharactersMod31
import Erdos478GapCharactersMod37
import Erdos478GapCharactersMod41
import Erdos478GapCharactersMod43
import Erdos478GapCharactersMod47
import Erdos478GapSignCoordinates

/-! The fourteen rational discriminant square classes are independent. -/

namespace Erdos478.DiscriminantCharacters
open Finset

theorem all_reductions (i j : Fin 14) :
    gapValue (modulusAt i) (lengthAt j) = some (residues i j) := by
  fin_cases i
  · exact checked_mod_3 j
  · exact checked_mod_5 j
  · exact checked_mod_7 j
  · exact checked_mod_11 j
  · exact checked_mod_13 j
  · exact checked_mod_17 j
  · exact checked_mod_19 j
  · exact checked_mod_23 j
  · exact checked_mod_29 j
  · exact checked_mod_31 j
  · exact checked_mod_37 j
  · exact checked_mod_41 j
  · exact checked_mod_43 j
  · exact checked_mod_47 j

theorem integral_reductions (i j : Fin 14) :
    (gapDiscriminant (lengthAt j) : ZMod (modulusAt i)) = (residues i j : ZMod (modulusAt i)) :=
  gap_value_correct _ _ (prime_moduli i).pos (all_reductions i j)

/-- Every nonempty subcollection of the fourteen gap discriminants has a
nonsquare product over the rationals. -/
theorem discriminants_independent {S : Finset (Fin 14)} (hS : S.Nonempty) :
    ¬IsSquare (∏ j ∈ S, (gapDiscriminant (lengthAt j) : ℚ)) := by
  intro h
  exact hS.ne_empty (empty_of_product_square _ integral_reductions S h)

#print axioms all_reductions
#print axioms discriminants_independent
end Erdos478.DiscriminantCharacters
