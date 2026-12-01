import Erdos478GapDiscriminantInputs

/-! The fourteen integral gap discriminants reduced modulo 31. -/

namespace Erdos478.DiscriminantCharacters
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem checked_mod_31 (j : Fin 14) : gapValue 31 (lengthAt j) = some (residues 9 j) := by
  fin_cases j <;> decide +kernel

#print axioms checked_mod_31
end Erdos478.DiscriminantCharacters
