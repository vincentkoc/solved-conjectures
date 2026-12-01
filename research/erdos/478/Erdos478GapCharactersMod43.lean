import Erdos478GapDiscriminantInputs

/-! The fourteen integral gap discriminants reduced modulo 43. -/

namespace Erdos478.DiscriminantCharacters
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem checked_mod_43 (j : Fin 14) : gapValue 43 (lengthAt j) = some (residues 12 j) := by
  fin_cases j <;> decide +kernel

#print axioms checked_mod_43
end Erdos478.DiscriminantCharacters
